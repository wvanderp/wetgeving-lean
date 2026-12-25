import Wetgeving.Rijk.Gemeentewet.H01.Begripsbepalingen
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Gemeentewet, hoofdstuk XV: de andere belastingen (art. 222–229b)

Bron: BWBR0005416, toestand 1 oktober 2026.
<https://wetten.overheid.nl/BWBR0005416/2026-10-01>
-/

namespace Wetgeving.Gemeentewet

open Kalender

/-! ## Art. 222: baatbelasting -/

/-- De gang van zaken bij een baatbelasting. -/
@[artikel "222"]
structure Baatbelasting where
  /-- Lid 2: het besluit van de raad over welk deel van de lasten wordt verhaald. -/
  bekostigingsbesluit : Option Dag
  /-- Lid 2: dat besluit duidt het gebied aan. -/
  gebiedAangeduid : Bool
  aanvangVoorzieningen : Dag
  voltooid : Dag
  /-- Lid 3: het tijdstip in de verordening waarnaar de baat wordt beoordeeld. -/
  peiltijdstip : Dag
  /-- Lid 4: het besluit tot invoering. -/
  invoering : Dag
  deriving DecidableEq, Repr

/-- Art. 222 lid 2–4: eerst het bekostigingsbesluit en dan pas beginnen; de baat peilen uiterlijk een jaar, en invoeren uiterlijk twee jaar
na de voltooiing. -/
@[artikel "222" 2, artikel "222" 3, artikel "222" 4]
def Baatbelasting.opTijd (b : Baatbelasting) : Bool :=
  b.bekostigingsbesluit.any (fun d => decide (d < b.aanvangVoorzieningen)) && b.gebiedAangeduid &&
    decide (b.peiltijdstip ≤ jarenLater b.voltooid 1) && decide (b.invoering ≤ jarenLater b.voltooid 2)

/-- Een vergeten bekostigingsbesluit is niet te herstellen: als de voorzieningen er zijn, kan de belasting niet meer. -/
theorem Baatbelasting.eerstBesluiten (b : Baatbelasting) (d : Dag) (h : b.bekostigingsbesluit = some d)
    (hl : ¬ d < b.aanvangVoorzieningen) : b.opTijd = false := by simp [opTijd, h, hl]

/-- Art. 222 lid 1: geen baatbelasting als de lasten voor deze zaak al door een overeenkomst of via art. 13.18 van de Omgevingswet zijn of
behoren te worden voldaan. -/
@[artikel "222" 1]
def art222_lid1_kanHeffen (gebaat inBepaaldGedeelte krachtensOvereenkomst viaOmgevingswet : Bool) : Bool :=
  gebaat && inBepaaldGedeelte && !krachtensOvereenkomst && !viaOmgevingswet

vereist Omgevingswet art "13.18" voor art222_lid1_kanHeffen omdat "kostenverhaal langs de weg van de Omgevingswet gaat voor"

/-- Art. 222 lid 1 en 2: de omslag blijft binnen het deel van de lasten dat de raad vooraf bepaalde (`procent`). -/
@[artikel "222" 1, artikel "222" 2]
def art222_omslagToegestaan (lasten procent : Nat) (omslag : List Nat) : Bool :=
  decide (procent ≤ 100) && decide (100 * omslag.sum ≤ procent * lasten)

/-- Wat het bekostigingsbesluit ook zegt, de gebate eigenaren samen betalen nooit meer dan de lasten. -/
theorem art222_nooitWinst (lasten procent : Nat) (omslag : List Nat) (h : art222_omslagToegestaan lasten procent omslag = true) :
    omslag.sum ≤ lasten := by
  simp only [art222_omslagToegestaan, Bool.and_eq_true, decide_eq_true_eq] at h
  have := Nat.mul_le_mul_right lasten h.1
  omega

/-- Art. 222 lid 5: ineens, of op verzoek in jaarlijkse termijnen, hooguit dertig. `none`: niet toegestaan. -/
@[artikel "222" 5]
def art222_lid5_jaren (verzoek : Option Nat) : Option Nat :=
  match verzoek with
  | none => some 1
  | some j => if 1 ≤ j ∧ j ≤ 30 then some j else none

/-! ## Art. 223 en 224: forensen en toeristen -/

/-- Waarom iemand hier overnacht. -/
@[artikel "223" 1, artikel "223" 2]
inductive Nachtreden where
  | gewoon
  /-- Lid 1: als verpleegde of verzorgde in een inrichting. -/
  | verpleging
  /-- Lid 2: tijdelijke waarneming van een openbare betrekking, een vergadering van een vertegenwoordigend orgaan of een overheidslast. -/
  | openbareDienst
  deriving DecidableEq, Repr

/-- Iemand die hier geen hoofdverblijf heeft of zou kunnen hebben, in één belastingjaar. -/
@[artikel "223"]
structure Forens where
  natuurlijkPersoon : Bool := true
  /-- Lid 3: naar de omstandigheden beoordeeld; de inschrijving beslist niet. -/
  hoofdverblijfHier : Bool := false
  nachten : List (Nachtreden × Nat) := []
  /-- Dagen waarop de persoon voor zich of het gezin een gemeubileerde woning beschikbaar houdt. -/
  dagenWoning : Nat := 0
  deriving DecidableEq, Repr

/-- De nachten die meetellen. Interpretatiekeuze: art. 223 lid 2 ("is op die grond niet belastingplichtig") haalt alleen de nachten voor de
openbare dienst uit de telling; de ruimere lezing stelt de hele persoon vrij. -/
@[artikel "223" 1, artikel "223" 2]
def Forens.telbareNachten (f : Forens) : Nat := ((f.nachten.filter (·.1 == .gewoon)).map (·.2)).sum

/-- Art. 223 lid 1: meer dan negentig nachten, of op meer dan negentig dagen een gemeubileerde woning. -/
@[artikel "223" 1, artikel "223" 2, artikel "223" 3]
def Forens.belastingplichtig (f : Forens) : Bool :=
  f.natuurlijkPersoon && !f.hoofdverblijfHier && (decide (90 < f.telbareNachten) || decide (90 < f.dagenWoning))

/-- Negentig is nog vrij, eenennegentig niet. De tweede woning telt ook als er niemand slaapt. -/
example : (Forens.mk true false [(.gewoon, 90)] 90).belastingplichtig = false ∧ (Forens.mk true false [(.gewoon, 91)] 0).belastingplichtig ∧
    (Forens.mk true false [] 365).belastingplichtig := by decide

/-- Art. 224 lid 1: toeristenbelasting ter zake van verblijf door wie niet als ingezetene met een adres in deze gemeente is ingeschreven. -/
@[artikel "224" 1]
def art224_belastbaar (verblijfHier ingeschrevenMetAdresHier : Bool) : Bool := verblijfHier && !ingeschrevenMetAdresHier

/-- Forensenbelasting kijkt naar het werkelijke hoofdverblijf, toeristenbelasting naar de inschrijving. Zo kan iemand voor hetzelfde
verblijf onder beide vallen, en iemand die hier woont maar niet is ingeschreven alleen onder de tweede. -/
theorem forensEnToerist :
    (Forens.mk true false [(.gewoon, 100)] 0).belastingplichtig = true ∧ art224_belastbaar true false = true ∧
      (Forens.mk true true [(.gewoon, 365)] 0).belastingplichtig = false := by decide

/-- Art. 224 lid 2: wie de belasting betaalt omdat hij verblijf biedt (`verblijfbieder`), mag haar verhalen op wie verblijft. -/
@[artikel "224" 2]
def art224_lid2_magVerhalen (gehevenVanVerblijfbieder : Bool) : Bool := gehevenVanVerblijfbieder

/-! ## Art. 225: parkeerbelasting -/

/-- Een voertuig dat ergens staat. -/
@[artikel "225" 2]
structure Stilstand where
  /-- Alleen zolang nodig is om direct in of uit te stappen, of direct te laden of lossen. -/
  inUitstappenOfLaden : Bool := false
  /-- Een terrein of weggedeelte in de gemeente dat openstaat voor het openbaar verkeer. -/
  openbaarTerrein : Bool := true
  /-- Een wettelijk voorschrift verbiedt het stilstaan op deze plaats. -/
  verboden : Bool := false
  deriving DecidableEq, Repr

/-- Art. 225 lid 2: is dit parkeren? -/
@[artikel "225" 2]
def Stilstand.parkeren (s : Stilstand) : Bool := !s.inUitstappenOfLaden && s.openbaarTerrein && !s.verboden

/-- Wie staat waar het niet mag, betaalt geen parkeerbelasting: daar hoort een boete bij, geen naheffing. -/
theorem Stilstand.verbodenOnbelast (s : Stilstand) (h : s.verboden = true) : s.parkeren = false := by simp [parkeren, h]

/-- Art. 225 lid 1 onder a en lid 8: plaats, tijdstip en wijze zijn aangewezen in de verordening, of door het college waar de verordening
dat bepaalt. -/
@[artikel "225" 1]
def art225_lid1_aangewezen (inVerordening doorCollege verordeningLaatAanCollege : Bool) : Bool :=
  inVerordening || (doorCollege && verordeningLaatAanCollege)

/-- Een huurovereenkomst die de houder overlegt (art. 225 lid 5 onder b). -/
@[artikel "225" 5]
structure Autohuur (P : Type) where
  huurder : P
  ingang : Dag
  einde : Dag
  deriving DecidableEq, Repr

/-- Art. 225 lid 5 onder b: aangegaan voor ten hoogste drie maanden, en de auto was op het moment van parkeren verhuurd. -/
@[artikel "225" 5]
def Autohuur.telt {P : Type} (h : Autohuur P) (parkeerdag : Dag) : Bool :=
  decide (h.einde ≤ maandenLater h.ingang 3) && decide (h.ingang ≤ parkeerdag) && decide (parkeerdag ≤ h.einde)

/-- Wat over een geparkeerd motorrijtuig met kenteken bekend is. -/
@[artikel "225" 4, artikel "225" 5, artikel "225" 6]
structure Parkeerfeit (P : Type) where
  dag : Dag
  /-- Lid 4: wie heeft betaald of te kennen geeft dat te willen. -/
  betaler : Option P := none
  /-- Lid 5: op wiens naam het kenteken stond. -/
  tenaamgestelde : P
  /-- Lid 5 onder a: op wiens naam het had moeten staan, als dat een ander blijkt te zijn. -/
  hadMoetenStaan : Option P := none
  /-- Lid 5 onder b. -/
  huur : Option (Autohuur P) := none
  /-- Lid 6: aannemelijk is dat een ander het voertuig tegen zijn wil gebruikte en dat dit niet te voorkomen was. -/
  tegenWil : Bool := false
  deriving DecidableEq, Repr

/-- Art. 225 lid 5: wie bij niet-betaling als parkeerder geldt. Interpretatiekeuze: blijkt zowel een andere houder als een huurder, dan
gaat de huurder voor; de wet regelt die samenloop niet. -/
@[artikel "225" 5]
def Parkeerfeit.houder {P : Type} (f : Parkeerfeit P) : P :=
  match f.huur.filter (·.telt f.dag) with
  | some h => h.huurder
  | none => f.hadMoetenStaan.getD f.tenaamgestelde

vereist Wegenverkeerswet1994 art "42" voor Parkeerfeit.houder omdat "het kentekenregister"

/-- Art. 225 lid 3–6: van wie de belasting wordt geheven. Lid 6 helpt alleen wie door lid 5 is aangewezen. -/
@[artikel "225" 3, artikel "225" 4, artikel "225" 5, artikel "225" 6]
def Parkeerfeit.belastingplichtige {P : Type} (f : Parkeerfeit P) : Option P :=
  match f.betaler with
  | some p => some p
  | none => if f.tegenWil then none else some f.houder

/-- Een verhuurder die een contract van drie maanden laat zien is vrij; met een leasecontract van een jaar betaalt hij zelf. -/
example :
    let parkeerfeit (tot : Datum) : Parkeerfeit String :=
      { dag := Datum.nr ⟨2024, 2, 9⟩, tenaamgestelde := "verhuurder", huur := some ⟨"huurder", Datum.nr ⟨2024, 1, 15⟩, tot.nr⟩ }
    (parkeerfeit ⟨2024, 4, 15⟩).belastingplichtige = some "huurder" ∧
      (parkeerfeit ⟨2025, 1, 15⟩).belastingplichtige = some "verhuurder" := by decide +kernel

/-- Wie een gestolen auto op zijn naam had staan, betaalt niet, tenzij hij toch heeft betaald. -/
theorem Parkeerfeit.gestolen {P : Type} (f : Parkeerfeit P) (h : f.tegenWil = true) (hb : f.betaler = none) :
    f.belastingplichtige = none := by simp [belastingplichtige, h, hb]

/-- Art. 225 lid 7: voor een parkeervergunning betaalt de aanvrager, wie er ook parkeert. -/
@[artikel "225" 7]
def art225_lid7_belastingplichtige {P : Type} (aanvrager _parkeerder : P) : P := aanvrager

/-- Art. 225 lid 8: waarvan het tarief mag afhangen. Interpretatiekeuze: de opsomming is volledig; art. 219 lid 2 zou ook andere maatstaven
toelaten als zij alleen voorbeelden gaf. -/
@[artikel "225" 8]
inductive Parkeertariefgrond where
  | parkeerduur | parkeertijd | oppervlakte | ligging
  /-- Iets anders, zoals de uitstoot van de auto. -/
  | anders
  deriving DecidableEq, Repr

@[inherit_doc Parkeertariefgrond, artikel "225" 8]
def Parkeertariefgrond.toegestaan (g : Parkeertariefgrond) : Bool := g != .anders

/-! ## Art. 226–228a: honden, reclame, precario en riool -/

/-- Art. 226 lid 2 en 3: de honden van alle leden van een huishouden tellen bij één houder, die de heffingsambtenaar aanwijst. `tarief n`: het
bedrag voor de n-de hond. -/
@[artikel "226" 1, artikel "226" 2, artikel "226" 3]
def art226_hondenbelasting (tarief : Nat → Nat) (hondenPerLid : List Nat) : Nat :=
  ((List.range hondenPerLid.sum).map fun i => tarief (i + 1)).sum

/-- Bij een oplopend tarief kan een gezin de honden dus niet voordelig over de leden verdelen. -/
example : let tarief (n : Nat) := if n = 1 then 60 else 100
    art226_hondenbelasting tarief [1, 1] = 160 ∧ art226_hondenbelasting tarief [2] = 160 := by decide

/-- Het aantal honden telt, niet de verdeling binnen het huishouden. -/
theorem art226_verdelingMaaktNietUit (t : Nat → Nat) (a b : List Nat) (h : a.sum = b.sum) :
    art226_hondenbelasting t a = art226_hondenbelasting t b := by simp [art226_hondenbelasting, h]

/-- Art. 227: reclamebelasting voor openbare aankondigingen die vanaf de openbare weg zichtbaar zijn, ook op eigen grond. -/
@[artikel "227"]
def art227_belastbaar (openbareAankondiging zichtbaarVanafOpenbareWeg : Bool) : Bool := openbareAankondiging && zichtbaarVanafOpenbareWeg

/-- Art. 228 lid 2: netten waarvoor geen precariobelasting mag worden geheven. -/
@[artikel "228" 2]
inductive VrijgesteldNet where
  /-- a -/
  | drinkwater
  /-- b: een systeem voor elektriciteit of gas van een transmissie- of distributiesysteembeheerder. -/
  | energie
  /-- c -/
  | warmte
  deriving DecidableEq, Repr

vereist Drinkwaterwet art "7" lid 1 voor VrijgesteldNet omdat "onder a: infrastructuur voor drinkwater"
vereist Energiewet art "1.1" voor VrijgesteldNet omdat "onder b: transmissie- en distributiesysteembeheerder"
vereist Warmtewet art "38" voor VrijgesteldNet omdat "onder c: werken voor warmte"

/-- Art. 228: precariobelasting voor voorwerpen onder, op of boven gemeentegrond voor de openbare dienst. Een telecomkabel valt niet onder
lid 2. -/
@[artikel "228" 1, artikel "228" 2]
def art228_belastbaar (gemeentegrondOpenbareDienst : Bool) (net : Option VrijgesteldNet) : Bool :=
  gemeentegrondOpenbareDienst && net.isNone

/-- De kosten waarvoor een rioolheffing mag dienen (art. 228a). -/
@[artikel "228a" 1, artikel "228a" 3]
structure Rioolkosten where
  /-- Lid 1 onder a: huishoudelijk afvalwater en bedrijfsafvalwater. -/
  afvalwater : Nat
  /-- Lid 1 onder b: hemelwater en grondwater. -/
  hemelEnGrondwater : Nat
  /-- Lid 3: de btw die recht geeft op een bijdrage uit het compensatiefonds, per onderdeel. -/
  btwAfvalwater : Nat := 0
  btwHemelEnGrondwater : Nat := 0
  deriving DecidableEq, Repr

vereist WetOpHetBTWCompensatiefonds art "3" voor Rioolkosten omdat "lid 3: btw met recht op een bijdrage telt mee als kosten"

/-- Art. 228a lid 1 en 2: één heffing voor alles, of twee afzonderlijke. Interpretatiekeuze: "ter bestrijding van de kosten" betekent dat de
geraamde opbrengst niet boven de kosten uitgaat; anders dan art. 229b zegt de wet dat niet uitdrukkelijk. -/
@[artikel "228a" 1, artikel "228a" 2]
inductive Rioolheffing where
  | een (opbrengst : Nat)
  | twee (afvalwater hemelEnGrondwater : Nat)
  deriving DecidableEq, Repr

@[inherit_doc Rioolheffing, artikel "228a" 1, artikel "228a" 2, artikel "228a" 3]
def Rioolheffing.toegestaan (k : Rioolkosten) : Rioolheffing → Bool
  | .een o => decide (o ≤ k.afvalwater + k.btwAfvalwater + k.hemelEnGrondwater + k.btwHemelEnGrondwater)
  | .twee a h => decide (a ≤ k.afvalwater + k.btwAfvalwater) && decide (h ≤ k.hemelEnGrondwater + k.btwHemelEnGrondwater)

/-- Splitsen geeft geen extra ruimte, maar neemt ruimte weg: een overschot op het ene riool mag het andere dan niet meer dekken. -/
theorem Rioolheffing.splitsenIsStrenger (k : Rioolkosten) (a h : Nat) (hs : (Rioolheffing.twee a h).toegestaan k = true) :
    (Rioolheffing.een (a + h)).toegestaan k = true := by
  simp only [toegestaan, Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
  omega

/-! ## Art. 229–229b: rechten (leges en retributies) -/

/-- Art. 229 lid 1: waarvoor rechten kunnen worden geheven. -/
@[artikel "229" 1]
inductive Recht where
  | gebruikBezittingen   -- a
  | genotDiensten        -- b
  | vermakelijkheden     -- c
  deriving DecidableEq, Repr

/-- Art. 229 lid 1 en 2 met 229a: kan hiervoor een recht worden geheven? Voorzieningen en diensten die de rioolheffing kan bekostigen,
vallen af, behalve een nieuwe aansluiting. Bij a en b hoeft het feit niet in de gemeente plaats te vinden. -/
@[artikel "229" 1, artikel "229" 2, artikel "229a"]
def Recht.kanHeffen (r : Recht) (bekostigbaarMetRioolheffing isAansluiting binnenGemeente : Bool) : Bool :=
  (!bekostigbaarMetRioolheffing || isAansluiting) && (binnenGemeente || r != .vermakelijkheden)

vereist Omgevingswet art "2.16" voor Recht.kanHeffen omdat "lid 2: aansluiting op de riolering of een ander passend systeem"

/-- Voor de rioolkosten bestaat precies één weg: wat art. 228a kan dekken, kan niet nog eens als recht. -/
theorem Recht.nietNaastRioolheffing (r : Recht) (b : Bool) : r.kanHeffen true false b = false := by simp [kanHeffen]

/-- Eén dienst of voorziening in een verordening (art. 229b). -/
@[artikel "229b" 1, artikel "229b" 2]
structure Rechtenpost where
  recht : Recht
  geraamdeBaten : Nat
  geraamdeLasten : Nat
  /-- Lid 2 onder a: bijdragen aan reserves en voorzieningen voor noodzakelijke vervanging. -/
  vervanging : Nat := 0
  /-- Lid 2 onder b: btw die recht geeft op een bijdrage uit het compensatiefonds. -/
  btw : Nat := 0
  deriving DecidableEq, Repr

vereist WetOpHetBTWCompensatiefonds art "3" voor Rechtenpost omdat "lid 2 onder b: btw met recht op een bijdrage telt als last"

/-- Art. 229b lid 2: de lasten die meetellen. -/
@[artikel "229b" 2]
def Rechtenpost.lasten (p : Rechtenpost) : Nat := p.geraamdeLasten + p.vervanging + p.btw

/-- Art. 229b lid 1: de geraamde baten van de rechten onder a en b gaan niet uit boven de lasten. Interpretatiekeuze: "in verordeningen" en
"de rechten" slaan op het totaal van de verordening; strenger is de toets per dienst. -/
@[artikel "229b" 1]
def art229b_toegestaan (posten : List Rechtenpost) : Bool :=
  let begrensd := posten.filter (·.recht != .vermakelijkheden)
  decide ((begrensd.map (·.geraamdeBaten)).sum ≤ (begrensd.map (·.lasten)).sum)

/-- Een dure vergunning mag een goedkope dienst in dezelfde verordening meebetalen; los zou zij te duur zijn. Aan rechten voor
vermakelijkheden stelt art. 229b geen grens. -/
theorem art229b_kruissubsidie :
    art229b_toegestaan [⟨.genotDiensten, 150, 100, 0, 0⟩, ⟨.genotDiensten, 40, 90, 0, 0⟩] = true ∧
      art229b_toegestaan [⟨.genotDiensten, 150, 100, 0, 0⟩] = false ∧
      art229b_toegestaan [⟨.vermakelijkheden, 1000, 1, 0, 0⟩] = true := by decide

/-- Art. 229 lid 3: voor welke paragrafen van hoofdstuk XV rechten als gemeentelijke belastingen gelden: § 1, 3 en 4, niet § 2. -/
@[artikel "229" 3]
def art229_lid3_rechtIsBelasting (paragraaf : Nat) : Bool := [1, 3, 4].contains paragraaf

end Wetgeving.Gemeentewet
