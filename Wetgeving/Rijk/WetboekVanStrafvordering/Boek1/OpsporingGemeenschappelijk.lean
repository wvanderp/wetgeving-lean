import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.BijzondereOpsporing
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Gegevensvastlegging

/-!
# Wetboek van Strafvordering, Boek 1, titel VA en VC tot en met VF (art. 126v–126z, 126zt–126zu en 126aa–126jj)

Bron: BWBR0001903, toestand van 1 juli 2026.

Hulp door burgers, de gemeenschappelijke regels voor de bijzondere bevoegdheden, het verkennend onderzoek en de kentekengegevens.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-! ## Titel VA en VC: burgers die helpen -/

/-- Een overeenkomst waarbij een burger helpt opsporen (art. 126v–126z, 126zt en 126zu). -/
@[artikel "126v" 1, artikel "126w" 1, artikel "126x" 1, artikel "126ij" 1, artikel "126z" 1, artikel "126zt" 1, artikel "126zu" 1]
structure Burgerhulp where
  bevoegdheid : Opsporingsbevoegdheid
  zaak : Opsporingszaak
  belang : Bool := true
  dringend : Bool := false
  /-- De officier oordeelt dat een opsporingsambtenaar dit niet kan doen. -/
  ambtenaarKanNiet : Bool := false
  /-- Schriftelijk, met rechten en plichten, uitvoering en duur. -/
  schriftelijk : Bool := true
  deriving DecidableEq, Repr

/-- Art. 126v–126z, 126zt en 126zu: is de overeenkomst mogelijk? Een burger kan stelselmatig inwinnen, infiltreren en pseudokopen; de
drempel is die van de ambtenaar. Infiltratie en pseudokoop alleen als een ambtenaar het niet kan. -/
@[artikel "126v" 1, artikel "126v" 2, artikel "126v" 3, artikel "126v" 4, artikel "126w" 1, artikel "126w" 2, artikel "126w" 4, artikel "126w" 5,
  artikel "126x" 1, artikel "126x" 2, artikel "126x" 4, artikel "126ij" 1, artikel "126ij" 2, artikel "126ij" 4, artikel "126ij" 5,
  artikel "126z" 1, artikel "126z" 2, artikel "126z" 4, artikel "126zt" 1, artikel "126zt" 2, artikel "126zt" 3, artikel "126zu" 1]
def Burgerhulp.mogelijk (b : Burgerhulp) : Bool :=
  let e := b.bevoegdheid.eisen b.zaak.regime
  b.schriftelijk && b.belang && e.drempel.gehaald b.zaak && (!e.dringend || b.dringend) && match b.bevoegdheid with
    | .undercoverInwinnen => true
    | .infiltratie | .pseudokoop => b.ambtenaarKanNiet
    | _ => false

/-- **Voor een burgerinfiltrant is nooit een rechter nodig.** Het wetboek vraagt alleen het oordeel van de officier dat een ambtenaar het niet
kan. -/
theorem burgerinfiltratie_zonderRechter (r : Regime) : (Opsporingsbevoegdheid.infiltratie.eisen r).machtigingRC = false := by
  cases r <;> rfl

/-- Art. 126w lid 6 (ook voor art. 126x en 126zu): strafbare handelingen alleen met voorafgaande toestemming van de officier; bij dringende
noodzaak mondeling, en dan binnen drie dagen op schrift. -/
@[artikel "126w" 6, artikel "126x" 4, artikel "126zu" 2]
def burger_strafbaarHandelen (toestemmingSchriftelijk mondelingBijNood : Bool) (gegeven opSchrift : Dag) : Bool :=
  toestemmingSchriftelijk || (mondelingBijNood && tijdig gegeven 3 opSchrift)

/-- Art. 126w lid 3, 126x lid 3, 126ij lid 3, 126z lid 3, 126zt lid 2 en 126zu lid 2: het uitlokverbod geldt ook voor de burger. -/
@[artikel "126w" 3, artikel "126x" 3, artikel "126ij" 3, artikel "126z" 3, artikel "126zt" 2, artikel "126zu" 2]
def burger_uitlokverbod (opzetVooraf : Bool) : Bool := uitlokverbod opzetVooraf

/-- **Voor een burger die undercover informatie inwint, is er geen uitlokverbod geschreven**: art. 126v kent het niet, en art. 126zt lid 2
verklaart het alleen voor pseudokoop van toepassing. Ook voor de ambtenaar (art. 126j) ontbreekt het. -/
def uitlokverbod_geschreven : Opsporingsbevoegdheid → Bool
  | .infiltratie | .pseudokoop => true
  | _ => false

/-- Art. 126w lid 7 en 8 (en 126ij lid 6): de officier beëindigt zodra de voorwaarden wegvallen; wijzigen kan schriftelijk, en de redenen legt
hij binnen drie dagen vast. -/
@[artikel "126w" 7, artikel "126w" 8, artikel "126ij" 6]
def burger_redenenOpTijd (wijziging vastgelegd : Dag) : Bool := tijdig wijziging 3 vastgelegd

/-- Art. 126zu lid 2 verklaart lid 3, 4 en 6 van art. 126w van toepassing, niet lid 7: een plicht om de burgerinfiltratie bij terrorisme te
beëindigen als de voorwaarden wegvallen, ontbreekt dus. -/
@[artikel "126zu" 2]
def art126zu_van126w : List Nat := [3, 4, 6]

example : art126zu_van126w.contains 7 = false := by decide

/-! ## Titel VD: algemene regels -/

/-- Wat er gebeurt met een stuk uit een bijzondere bevoegdheid (art. 126aa lid 1 en 2). -/
@[artikel "126aa" 1, artikel "126aa" 2]
inductive Stukbestemming where
  | voegen | nietVoegen | vernietigen
  deriving DecidableEq, Repr

/-- Art. 126aa lid 1 en 2: voegen wat van betekenis is. Mededelingen van of aan een geheimhouder of journalist (`verschoonbaar`) worden
vernietigd; andere mededelingen van die persoon gaan alleen met machtiging van de rechter-commissaris in het dossier. -/
@[artikel "126aa" 1, artikel "126aa" 2, artikel "126aa" 3]
def art126aa_stuk (vanBetekenis metGeheimhouder verschoonbaar machtigingRC : Bool) : Stukbestemming :=
  if metGeheimhouder && verschoonbaar then .vernietigen
  else if vanBetekenis && (!metGeheimhouder || machtigingRC) then .voegen
  else .nietVoegen

/-- **Een afgeluisterd gesprek met een advocaat wordt vernietigd, ook als het de verdachte vrijpleit.** Betekenis voor de zaak speelt geen
rol. -/
theorem art126aa_advocaat (b m : Bool) : art126aa_stuk b true true m = .vernietigen := rfl

/-- Art. 126aa lid 4 en 5: is er niets gevoegd, dan vermeldt het dossier dat de bevoegdheid is gebruikt, tenzij art. 149b dat afschermt. De
verdachte of raadsman kan schriftelijk om voeging verzoeken. -/
@[artikel "126aa" 4, artikel "126aa" 5]
def art126aa_melding (ietsGevoegd afgeschermd149b : Bool) : Bool := !ietsGevoegd && !afgeschermd149b

/-- Art. 126bb lid 4: de bevoegdheden waarvan de betrokkene geen bericht krijgt. -/
@[artikel "126bb" 4]
def art126bb_zonderBericht : List String := ["126na", "126ua", "126nc", "126uc", "126zi", "126zk", "126zq", "126zr", "126zs"]

/-- Art. 126bb lid 1, 3 en 4: moet de betrokkene bericht krijgen? Zodra het onderzoek het toelaat en als uitreiking kan. Niet als de
verdachte het al uit het dossier weet, of als het gebruik wordt afgeschermd (art. 126aa lid 4, tweede zin). -/
@[artikel "126bb" 1, artikel "126bb" 3, artikel "126bb" 4]
def art126bb_bericht (b : Opsporingsbevoegdheid) (r : Regime) (onderzoekLaatToe uitreikingMogelijk verdachteWeetHetUitDossier
    afgeschermd : Bool) : Bool :=
  !((b.artikel r).any art126bb_zonderBericht.contains) && onderzoekLaatToe && uitreikingMogelijk && !verdachteWeetHetUitDossier &&
    !afgeschermd

/-- De opsporingsbevoegdheden waarvan geen bericht volgt, zijn per regime dezelfde twee: gebruikersgegevens en identificerende gegevens; bij
terrorisme komen de fouilleringsbevoegdheden erbij. -/
theorem art126bb_welke (r : Regime) :
    Opsporingsbevoegdheid.alle.filter (fun b => (b.artikel r).any art126bb_zonderBericht.contains) =
      [.gebruikersgegevens, .identificerendeGegevens] ++
        (if r = .terrorisme then [.voorwerpen, .vervoermiddelen, .kleding] else []) := by cases r <;> decide

/-- Art. 126bb lid 2 onder c: de bepalingen waarbij de rechthebbende van een betreden besloten plaats betrokkene is. -/
@[artikel "126bb" 2]
def art126bb_rechthebbendePlaats : List (String × Nat) :=
  [("126g", 2), ("126k", 0), ("126l", 2), ("126o", 2), ("126r", 0), ("126s", 2), ("126zd", 3)]

/-- De bepalingen waarmee een besloten plaats heimelijk kan worden betreden; lid 0 is het hele artikel. -/
def heimelijkBetreden : List (String × Nat) :=
  [("126g", 2), ("126k", 0), ("126l", 2), ("126o", 2), ("126r", 0), ("126s", 2), ("126zd", 1), ("126zd", 3), ("126zf", 2)]

/-- **Bij terrorisme hoort de bewoner niet dat er is afgeluisterd.** Art. 126zf lid 2 (afluisteren in een plaats of woning) en art. 126zd
lid 1 onder d (een plaats betreden) ontbreken in de lijst van art. 126bb, terwijl de parallelle bepalingen van titel IVA en V er wel in
staan. Wie zelf is afgeluisterd, krijgt het bericht wel (onderdeel a). -/
theorem art126bb_vergeten :
    heimelijkBetreden.filter (fun a => !art126bb_rechthebbendePlaats.contains a) = [("126zd", 1), ("126zf", 2)] := by decide

/-- Art. 126bb lid 5: de vorderingen waarover de ontvanger moet zwijgen: "126n, 126na, 126nc tot en met 126ni, 126u, 126ua, 126uc tot en met 126ui, 126zh,
126zi en 126zja tot en met 126zp". Sinds 4 februari 2025 horen de gebruikers- en verkeersgegevens erbij. -/
@[artikel "126bb" 5]
def art126bb_zwijgartikelen : List String :=
  ["126n", "126na", "126nc", "126nd", "126nda", "126ne", "126nf", "126ng", "126nh", "126ni", "126u", "126ua", "126uc", "126ud", "126ue", "126uf",
   "126ug", "126uh", "126ui", "126zh", "126zi", "126zja", "126zk", "126zl", "126zm", "126zn", "126zo", "126zp"]

/-- Art. 126bb lid 5: wie gegevens moet verstrekken, zwijgt daarover. -/
@[artikel "126bb" 5]
def art126bb_zwijgen (b : Opsporingsbevoegdheid) (r : Regime) : Bool := (b.artikel r).any art126bb_zwijgartikelen.contains

/-- Elke vordering om gegevens is geheim, in elk regime. Medewerking aan een tap staat er niet bij. -/
theorem art126bb_zwijgen_welke (r : Regime) :
    Opsporingsbevoegdheid.alle.filter (art126bb_zwijgen · r) =
      [.verkeersgegevens, .gebruikersgegevens, .identificerendeGegevens, .gegevens] ++ (if r = .verdenking then [.camerabeelden] else []) ++
        [.toekomstigeGegevens, .directeVerstrekking, .gevoeligeGegevens, .opgeslagenBerichten, .ontsleuteling, .bevriezing] := by
  cases r <;> decide

/-- **Wie zijn naam en adres door zijn provider aan de politie laat geven, hoort dat van niemand**: de officier hoeft het niet te melden (lid 4) en de
provider mag het niet zeggen (lid 5). -/
theorem art126bb_niemandZegtHet (r : Regime) (o u v a : Bool) :
    art126bb_bericht .gebruikersgegevens r o u v a = false ∧ art126bb_zwijgen .gebruikersgegevens r = true := by
  cases r <;> cases o <;> cases u <;> cases v <;> cases a <;> decide

/-- **Bij een verkennend onderzoek mag de provider wel praten.** Art. 126ii lid 2 zegt sinds 4 februari 2025 dat alleen lid 1 tot en met 4 van art. 126bb
buiten toepassing blijven, zodat lid 5 zou gelden, maar dat lid noemt art. 126ii niet. -/
theorem art126ii_nietGenoemd : art126bb_zwijgartikelen.contains "126ii" = false := by decide

/-- Bewaren en vernietigen (art. 126cc en 126dd). -/
@[artikel "126cc" 1, artikel "126cc" 2, artikel "126cc" 3]
structure Bewaarstuk where
  /-- De dag waarop de zaak eindigde, of waarop vaststond dat er geen zaak komt (lid 3). -/
  zaakGeeindigd : Option Dag
  /-- De laatste mededeling van art. 126bb. -/
  laatsteMededeling : Option Dag
  anderGebruik : Option Anderegebruik := none
  deriving DecidableEq, Repr

/-- Art. 126cc lid 2 en 3 en 126dd lid 2: vanaf welke dag moet het stuk worden vernietigd? Twee maanden (zestig dagen) na het einde van de
zaak én de laatste mededeling. Bewaring en vernietiging regelt een algemene maatregel van bestuur (lid 4). -/
@[artikel "126cc" 1, artikel "126cc" 2, artikel "126cc" 3, artikel "126cc" 4, artikel "126dd" 1, artikel "126dd" 2]
def Bewaarstuk.vernietigenVanaf (s : Bewaarstuk) : Option Dag :=
  match s.zaakGeeindigd, s.laatsteMededeling, s.anderGebruik.any (·.loopt) with
  | some z, some m, false => some (max z m + art136_maand 2)
  | _, _, _ => none

/-- **Wie nooit bericht krijgt, wiens gesprekken blijven bewaard.** Zonder laatste mededeling begint de termijn van twee maanden niet te
lopen. -/
theorem art126cc_zonderMededeling (z : Option Dag) (g : Option Anderegebruik) :
    ({ zaakGeeindigd := z, laatsteMededeling := none, anderGebruik := g } : Bewaarstuk).vernietigenVanaf = none := by
  cases z <;> rfl

/-- Art. 126cc lid 5 en 6: in een binnengedrongen computer gevonden gegevens ontoegankelijk maken (zoals art. 125o) en wat geen betekenis heeft
vernietigen (zoals art. 125n). -/
@[artikel "126cc" 5, artikel "126cc" 6]
def art126cc_ontoegankelijk (feitMetGegevensGepleegd : Bool) (doel : Option Ontoegankelijkdoel) (f : Feit) (aangewezen : Bool) : Bool :=
  art125o_mogelijk feitMetGegevensGepleegd doel && Binnendringdoel.ontoegankelijkMaken.mogelijk f aangewezen

/-- Art. 126ee: een algemene maatregel van bestuur regelt opslag, techniek, controle, bewerking en tegenonderzoek van hulpmiddelen. -/
@[artikel "126ee"]
def art126ee_onderwerpen : List String :=
  ["opslag, verstrekking, plaatsing en verwijdering", "technische eisen", "controle", "instellingen voor bewerking", "wijze van bewerking"]

/-- De vondst van verboden, gevaarlijke voorwerpen tijdens een bijzondere bevoegdheid (art. 126ff). -/
@[artikel "126ff" 1, artikel "126ff" 2, artikel "126ff" 3]
structure Doorlating where
  /-- Lid 1: het bezit is verboden wegens gevaar voor gezondheid of veiligheid. -/
  gevaarlijkEnVerboden : Bool
  vindplaatsBekend : Bool
  /-- Lid 1: uitstel in het belang van het onderzoek, met het oogmerk later in beslag te nemen. -/
  uitstel : Bool := false
  /-- Lid 2 en 3: schriftelijk bevel van de officier, met een zwaarwegend opsporingsbelang. -/
  bevelNietInBeslag : Bool := false
  deriving DecidableEq, Repr

/-- **Verbod op doorlaten**: moet nu in beslag worden genomen? Ook als een burger meewerkt (lid 4). -/
@[artikel "126ff" 1, artikel "126ff" 2, artikel "126ff" 4]
def Doorlating.inbeslagnemingsplicht (d : Doorlating) : Bool :=
  d.gevaarlijkEnVerboden && d.vindplaatsBekend && !d.uitstel && !d.bevelNietInBeslag

/-- Art. 126ffa: het melden van een onbekende kwetsbaarheid uitstellen kan alleen schriftelijk, met een zwaarwegend belang en met machtiging
van de rechter-commissaris. Zonder bevel moet de producent het horen. -/
@[artikel "126ffa" 1, artikel "126ffa" 2, artikel "126ffa" 3, artikel "126ffa" 4]
def art126ffa_uitstel (onbekendeKwetsbaarheid zwaarwegendBelang schriftelijk machtigingRC : Bool) : Bool :=
  onbekendeKwetsbaarheid && zwaarwegendBelang && schriftelijk && machtigingRC

/-! ## Titel VE: verkennend onderzoek -/

/-- Een verkennend onderzoek (art. 126gg): naar misdrijven binnen een verzameling van personen, ter voorbereiding van opsporing. -/
@[artikel "126gg"]
structure VerkennendOnderzoek where
  /-- Lid 1: aanwijzingen van misdrijven van art. 67 lid 1 met een ernstige inbreuk op de rechtsorde. -/
  aanwijzingen : Bool
  bevelOfficier : Bool
  /-- Art. 126hh en 126ii: het doel is de opsporing van terroristische misdrijven. -/
  terrorisme : Bool := false
  deriving DecidableEq, Repr

@[artikel "126gg" 1]
def VerkennendOnderzoek.toegestaan (v : VerkennendOnderzoek) : Bool := v.aanwijzingen && v.bevelOfficier

/-- Art. 126gg lid 2: de officier kan het beginsel van doelbinding (art. 5 lid 1 onder b AVG) buiten toepassing laten voor aangewezen openbare
registers. -/
@[artikel "126gg" 2]
def art126gg_zonderDoelbinding (noodzakelijk openbaarRegisterBijWet : Bool) : Bool := noodzakelijk && openbaarRegisterBijWet

/-- Art. 126hh lid 1: een heel gegevensbestand vorderen: alleen bij terrorisme en met machtiging van de rechter-commissaris. Geheimhouders
hoeven niet te voldoen als hun geheim eraan in de weg staat; verwanten en wie zichzelf belast zijn niet genoemd. -/
@[artikel "126hh" 1]
def art126hh_verplicht (v : VerkennendOnderzoek) (machtigingRC toegang : Bool) (wie : Verschoner) : Bool :=
  v.toegestaan && v.terrorisme && machtigingRC && toegang && !(match wie with | .geheimhouder strijdig => strijdig | _ => false)

/-- **Een verwant van de verdachte moet een bestand wel leveren**, waar hij bij elke andere vordering vrijgesteld is (art. 96a lid 3). -/
theorem art126hh_verwant (v : VerkennendOnderzoek) (h1 : v.toegestaan = true) (h2 : v.terrorisme = true) :
    art126hh_verplicht v true true .verwant = true ∧ Verschoner.verwant.vrijgesteld = true := by
  simp [art126hh_verplicht, h1, h2, Verschoner.vrijgesteld]

/-- Art. 126hh lid 2–7: wat er na de bewerking met een gegeven gebeurt. Resultaat van betekenis wordt verder gebruikt, ook voor de opsporing van
terrorisme; al het andere wordt vernietigd, tenzij het nodig is om de bewerking te controleren. -/
@[artikel "126hh" 2, artikel "126hh" 3, artikel "126hh" 4, artikel "126hh" 5, artikel "126hh" 6, artikel "126hh" 7]
def art126hh_bewaren (resultaat vanBetekenis nodigVoorControle : Bool) : Bool := (resultaat && vanBetekenis) || nodigVoorControle

/-- Art. 126ii: identificerende en gebruikersgegevens vorderen in een verkennend onderzoek: alleen bij terrorisme, en door de officier in plaats
van de opsporingsambtenaar. De betrokkene krijgt geen bericht van gebruikersgegevens (art. 126bb lid 1–4 blijft buiten toepassing). -/
@[artikel "126ii" 1, artikel "126ii" 2, artikel "126ii" 3]
def art126ii_vorderen (v : VerkennendOnderzoek) (b : Opsporingsbevoegdheid) (doorOfficier : Bool) : Bool :=
  v.toegestaan && v.terrorisme && doorOfficier && (b == .identificerendeGegevens || b == .gebruikersgegevens)

/-! ## Titel VF: kentekengegevens -/

/-- Art. 126jj lid 1: wie legt vast: politie en marechaussee, op of aan de openbare weg, met een kenbaar hulpmiddel. -/
@[artikel "126jj" 1]
def art126jj_vastleggen (functie : Art141_Functie) (openbareWeg kenbaar : Bool) : Bool :=
  art141_opsporingsambtenaar functie && openbareWeg && kenbaar &&
    match functie with | .politie _ | .marechaussee _ => true | _ => false

/-- Waarvoor de kentekengegevens worden geraadpleegd (art. 126jj lid 3). -/
@[artikel "126jj" 3]
inductive Kentekendoel where
  | misdrijf (f : Feit)
  /-- Een voortvluchtige (art. 6:1:6). -/
  | voortvluchtige
  deriving DecidableEq, Repr

/-- Art. 126jj lid 2 en 3: kan een kenteken van `vastgelegd` op dag `op` worden geraadpleegd? Vier weken na de vastlegging worden de gegevens
vernietigd; raadplegen kan alleen een geautoriseerde ambtenaar, bij bevel, en geautomatiseerd. -/
@[artikel "126jj" 2, artikel "126jj" 3, artikel "126jj" 4]
def Kentekendoel.raadplegen (d : Kentekendoel) (vastgelegd op : Dag) (geautoriseerd bevelOfficier : Bool) : Bool :=
  decide (op < vastgelegd + 28) && geautoriseerd && bevelOfficier &&
    match d with | .misdrijf f => f.voorlopigeHechtenis | .voortvluchtige => true

/-- **Een misdrijf dat pas na vier weken ontdekt wordt, laat geen kenteken meer na.** -/
theorem art126jj_vierWeken (d : Kentekendoel) (v op : Dag) (g b : Bool) (h : v + 28 ≤ op) : d.raadplegen v op g b = false := by
  have : ¬ op < v + 28 := Nat.not_lt.mpr h
  simp [Kentekendoel.raadplegen, this]

/-- Art. 126jj lid 4, laatste zin: een mondeling bevel staat binnen drie dagen op schrift. -/
@[artikel "126jj" 4]
def art126jj_opSchrift (gegeven opSchrift : Dag) : Bool := tijdig gegeven 3 opSchrift

/-- Art. 126jj lid 5–7: de Wet politiegegevens geldt voor deze gegevens grotendeels niet; een algemene maatregel van bestuur regelt de inzet, en
wordt pas voorgedragen vier weken nadat het ontwerp aan beide Kamers is overgelegd. -/
@[artikel "126jj" 5, artikel "126jj" 6, artikel "126jj" 7]
def art126jj_voordrachtVanaf (overgelegd : Dag) : Dag := overgelegd + 28

end Wetgeving.WetboekVanStrafvordering
