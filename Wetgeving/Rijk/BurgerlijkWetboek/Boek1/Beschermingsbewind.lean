import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Gemeenschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Volmacht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Beschermingsmaatregelen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.VoogdijBewind

/-!
# Burgerlijk Wetboek Boek 1, titel 19: onderbewindstelling ter bescherming van meerderjarigen (art. 1:431–1:449)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

Verzoekers, benoeming, begin en einde staan in `Beschermingsmaatregelen.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Instelling en omvang (art. 1:431–1:434) -/

/-- Een verzoek om bewind. -/
@[artikel "1:431" 1, artikel "1:431" 5]
structure Bewindsverzoek where
  /-- Bij een minderjarige kan het alleen vooruit (lid 2, `Beschermingsmaatregel.kanVoor`). -/
  meerderjarig : Bool := true
  /-- Waarvan zijn onvermogen het gevolg is; het kunnen er meer zijn. -/
  gronden : List Beschermingsgrond
  /-- Niet in staat zijn "ten volle zijn vermogensrechtelijke belangen behoorlijk waar te nemen". -/
  nietInStaat : Bool
  /-- Art. 1:431 lid 1 b vraagt dat dit tijdelijk is; onder a mag het ook duurzaam zijn. -/
  tijdelijk : Bool := false
  /-- Gevraagd voor een bepaalde tijd. -/
  bepaaldeTijd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:431 lid 1: wegens de lichamelijke of geestelijke toestand voor bepaalde of onbepaalde tijd; wegens verkwisting of schulden alleen tijdelijk. Een van de gronden is genoeg. -/
@[artikel "1:431" 1]
def Bewindsverzoek.kan (b : Bewindsverzoek) : Bool :=
  b.meerderjarig && b.nietInStaat && b.gronden.any fun g => Beschermingsmaatregel.bewind.grond g && (g != .verkwistingOfSchulden || (b.tijdelijk && b.bepaaldeTijd))

/-- **Schuldenbewind voor onbepaalde tijd bestaat niet.** Het kan wel telkens worden verlengd (art. 1:449 lid 3). Komen de schulden door een geestelijke toestand, dan kan het bewind ook daarom, en dan wel voor onbepaalde tijd. -/
theorem art1_431_schulden (n t : Bool) : ({ gronden := [.verkwistingOfSchulden], nietInStaat := n, tijdelijk := t } : Bewindsverzoek).kan = false ∧
    ({ gronden := [.verkwistingOfSchulden], nietInStaat := true, tijdelijk := true, bepaaldeTijd := true } : Bewindsverzoek).kan = true ∧
    ({ gronden := [.verkwistingOfSchulden, .toestand], nietInStaat := true } : Bewindsverzoek).kan = true ∧ ({ meerderjarig := false, gronden := [.toestand], nietInStaat := n } : Bewindsverzoek).kan = false := by cases n <;> cases t <;> decide

/-- Een goed van de betrokkene, wat het bewind betreft. -/
@[artikel "1:431" 5, artikel "1:433" 1, artikel "1:433" 2, artikel "1:434" 1]
structure Bewindsgoed where
  /-- Bij de instelling of een latere uitbreiding onder bewind gesteld. -/
  aangewezen : Bool
  /-- Zaaksvervanging, vruchten en andere voordelen van een goed onder bewind (art. 1:433 lid 1). -/
  voortgekomenUitAangewezen : Bool := false
  /-- Een gemeenschapsgoed dat alleen de echtgenoot bestuurt. -/
  bestuurtAlleenEchtgenoot : Bool := false
  /-- Art. 1:433 lid 2: later uit het bewind ontslagen; vanaf wanneer dat werkt, zegt `Beschermingsbeschikking.werktVanaf`. -/
  ontslagen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:431 lid 5, 1:433 en 1:434 lid 1: wat onder het bewind valt. De rechter wijst de goederen ambtshalve aan. `andersBepaald`: lid 1 van art. 1:433 geldt voor dit goed niet, omdat de rechter dat bij de instelling of later zo bepaalde. -/
@[artikel "1:431" 5, artikel "1:433" 1, artikel "1:433" 2, artikel "1:434" 1]
def Bewindsgoed.onderBewind (g : Bewindsgoed) (andersBepaald : Bool := false) : Bool := !g.bestuurtAlleenEchtgenoot && !g.ontslagen && (g.aangewezen || (g.voortgekomenUitAangewezen && !andersBepaald))

/-- Art. 1:433 lid 2: van wie een uitbreiding, een ontslag van een goed of een afwijking van lid 1 kan uitgaan: ambtshalve, of van wie het bewind kan vragen. Anders dan bij opheffing (art. 1:449 lid 2) noemt de wet de bewindvoerder niet. -/
@[artikel "1:433" 2]
def art1_433_wijzigen (g : Beschermingsgrond) : Initiatief → Bool
  | .ambtshalve => true
  | .beschermer | .medebeschermer => false
  | .verzoeker d => Beschermingsmaatregel.bewind.magVerzoeken d .nu g

/-- **De auto die voor de verkochte auto in de plaats kwam, valt onder het bewind tot de rechter hem eruit ontslaat.** De bewindvoerder kan dat niet zelf vragen, de rechthebbende wel, en de rechter kan het uit zichzelf. -/
theorem art1_433_auto (g : Bewindsgoed) (a : Bool) (b : Beschermingsgrond) : ({ aangewezen := false, voortgekomenUitAangewezen := true } : Bewindsgoed).onderBewind = true ∧ { g with ontslagen := true }.onderBewind a = false ∧
    ({ aangewezen := false, voortgekomenUitAangewezen := true } : Bewindsgoed).onderBewind true = false ∧
    art1_433_wijzigen b .ambtshalve = true ∧ art1_433_wijzigen b .beschermer = false ∧ art1_433_wijzigen b (.verzoeker .betrokkene) = true ∧ Beschermingsmaatregel.bewind.opheffen b .beschermer false true = true := by
  refine ⟨by decide, by simp [Bewindsgoed.onderBewind], by decide, rfl, rfl, rfl, rfl⟩

/-! ## Het adviesrecht van de gemeente (art. 1:432a) -/

/-- Een bewind in een gemeente. -/
@[artikel "1:432a" 1, artikel "1:432a" 2, artikel "1:432a" 3]
structure Gemeenteadvies where
  /-- Lid 1: het college heeft de griffier schriftelijk laten weten dat het wil adviseren. -/
  schriftelijkGemeld : Bool
  /-- Het heeft die verklaring schriftelijk ingetrokken; anders intrekken helpt niet. -/
  schriftelijkIngetrokken : Bool := false
  grond : Beschermingsgrond
  /-- Lid 3: bij een lichamelijke of geestelijke toestand zijn er ook problematische schulden. -/
  ookSchulden : Bool := false
  /-- Lid 3: de rechter maakte van zijn bevoegdheid gebruik. -/
  rechterVerplichtte : Bool := false
  deriving DecidableEq, Repr

/-- Lid 1: is art. 1:432a van toepassing? -/
@[artikel "1:432a" 1]
def Gemeenteadvies.vanToepassing (g : Gemeenteadvies) : Bool := g.schriftelijkGemeld && !g.schriftelijkIngetrokken

/-- Moet of kan de rechter de bewindvoerder verplichten de stukken te sturen? -/
@[artikel "1:432a" 1, artikel "1:432a" 2, artikel "1:432a" 3]
inductive Stukkenplicht where
  | moet
  | kan
  | niet
  deriving DecidableEq, Repr

@[artikel "1:432a" 1, artikel "1:432a" 2, artikel "1:432a" 3]
def Gemeenteadvies.stukken (g : Gemeenteadvies) : Stukkenplicht :=
  if !g.vanToepassing then .niet else match g.grond with
    | .verkwistingOfSchulden => .moet
    | .toestand => if g.ookSchulden then .kan else .niet
    | .drankOfDrugs => .niet

/-- Lid 2–4: moeten de stukken naar het college? Alleen dan kan het adviseren (lid 4, eerste zin). -/
@[artikel "1:432a" 2, artikel "1:432a" 3, artikel "1:432a" 4]
def Gemeenteadvies.magAdviseren (g : Gemeenteadvies) : Bool := match g.stukken with
  | .moet => true
  | .kan => g.rechterVerplichtte
  | .niet => false

/-- Lid 4, tweede zin: tot wanneer de bewindvoerder het college over de instelling bericht: twee weken. Letterlijk geldt dat voor elk bewind zolang het artikel van toepassing is; andere lezing: alleen als de stukken naar het college moeten. -/
@[artikel "1:432a" 4]
def Gemeenteadvies.berichtVoor (g : Gemeenteadvies) (instelling : Dag) : Option Dag := if g.vanToepassing then AlgemeneTermijnenwet.einddag instelling (.weken 2) else none

/-- Lid 2 en 3: tot wanneer hij de boedelbeschrijving en een plan van aanpak stuurt: drie maanden na de instelling. -/
@[artikel "1:432a" 2, artikel "1:432a" 3]
def Gemeenteadvies.stukkenVoor (g : Gemeenteadvies) (instelling : Dag) : Option Dag := if g.magAdviseren then AlgemeneTermijnenwet.einddag instelling (.maanden 3) else none

/-- Lid 5: tot wanneer het college adviseert: vier weken na ontvangst van de stukken. -/
@[artikel "1:432a" 5]
def Gemeenteadvies.adviesVoor (g : Gemeenteadvies) (stukkenOntvangen : Dag) : Option Dag := if g.magAdviseren then AlgemeneTermijnenwet.einddag stukkenOntvangen (.weken 4) else none

/-- Lid 5: aan wie het college het advies geeft. -/
@[artikel "1:432a" 5]
inductive Adviesontvanger where
  | griffier
  | rechthebbende
  | bewindvoerder
  deriving DecidableEq, Repr

/-- Lid 5: is het advies op tijd bij alle drie? `verstrekt`: aan wie, en wanneer. -/
@[artikel "1:432a" 5]
def Gemeenteadvies.opTijd (g : Gemeenteadvies) (stukkenOntvangen : Dag) (verstrekt : List (Adviesontvanger × Dag)) : Bool :=
  [Adviesontvanger.griffier, .rechthebbende, .bewindvoerder].all fun o => verstrekt.any fun (x, d) => x == o && (g.adviesVoor stukkenOntvangen).any (d ≤ ·)

/-- **Wil de gemeente niet adviseren, dan hoeft de bewindvoerder haar niets te sturen, en krijgt zij ook geen termijn.** Heeft iemand met dementie ook schulden, dan hangt het van de rechter af. -/
theorem art1_432a_termijnen (g : Gemeenteadvies) (h : g.vanToepassing = false) (d : Dag) : g.berichtVoor d = none ∧ g.stukkenVoor d = none ∧ g.adviesVoor d = none ∧
    (let z : Gemeenteadvies := { schriftelijkGemeld := true, grond := .toestand, ookSchulden := true }
     let n (m d : Nat) : Dag := Datum.nr ⟨2024, m, d⟩
     (z.stukkenVoor (n 2 9)) = none ∧ { z with rechterVerplichtte := true }.stukkenVoor (n 2 9) = some (n 5 13) ∧ z.berichtVoor (n 2 9) = some (n 2 23) ∧
     { z with rechterVerplichtte := true }.opTijd (n 5 8) [(.griffier, n 6 5), (.rechthebbende, n 6 5), (.bewindvoerder, n 6 5)] = true ∧
     { z with rechterVerplichtte := true }.opTijd (n 5 8) [(.griffier, n 6 5), (.rechthebbende, n 6 5)] = false ∧
     { z with rechterVerplichtte := true }.opTijd (n 5 8) [(.griffier, n 6 5), (.rechthebbende, n 6 5), (.bewindvoerder, n 6 6)] = false ∧ z.opTijd (n 5 8) [(.griffier, n 6 5), (.rechthebbende, n 6 5), (.bewindvoerder, n 6 5)] = false) := by
  refine ⟨by simp [Gemeenteadvies.berichtVoor, h], by simp [Gemeenteadvies.stukkenVoor, Gemeenteadvies.magAdviseren, Gemeenteadvies.stukken, h], by simp [Gemeenteadvies.adviesVoor, Gemeenteadvies.magAdviseren, Gemeenteadvies.stukken, h], by decide +kernel⟩

/-- Lid 6: wat er na een advies gebeurt. -/
@[artikel "1:432a" 6]
inductive Adviesgevolg where
  /-- De rechter beslist of het bewind wordt voortgezet dan wel beëindigd. -/
  | beslissingOverVoortzetting
  /-- De griffier stuurt het college een afschrift van die beschikking. -/
  | afschriftAanCollege
  deriving DecidableEq, Repr

/-- Lid 6: alleen bij een advies dat een "meer passende en minder verstrekkende voorziening" volstaat, moet de rechter opnieuw beslissen. -/
@[artikel "1:432a" 6]
def Gemeenteadvies.gevolg (g : Gemeenteadvies) (adviesLichterVolstaat : Bool) : List Adviesgevolg := if g.magAdviseren && adviesLichterVolstaat then [.beslissingOverVoortzetting, .afschriftAanCollege] else []

/-- Lid 6, derde zin: wie in hoger beroep kan tegen die beschikking. `volgens806`: hij kan het volgens art. 806 lid 1 onder a Rv; het college kan het "in afwijking" daarvan nooit. -/
@[artikel "1:432a" 6]
def art1_432a_hogerBeroep (door : Beschermingsverzoeker) (volgens806 : Bool) : Bool := volgens806 && door != .college

/-- Lid 7: mag het college gezondheidsgegevens van de rechthebbende verwerken? Alleen als dat "noodzakelijk is in het kader van" het advies, een uitzondering op het verbod van art. 9 AVG. -/
@[artikel "1:432a" 7]
def Gemeenteadvies.magGezondheidsgegevens (g : Gemeenteadvies) (noodzakelijkVoorAdvies : Bool) : Bool := g.magAdviseren && noodzakelijkVoorAdvies

/-- **De gemeente die zelf om het schuldenbewind vroeg, kan het daarna laten heroverwegen**, maar tegen de uitkomst kan zij niets doen; de rechthebbende wel. -/
theorem art1_432a_dubbeleRol : let g : Gemeenteadvies := { schriftelijkGemeld := true, grond := .verkwistingOfSchulden }
    Beschermingsmaatregel.bewind.magVerzoeken .college .nu .verkwistingOfSchulden = true ∧ g.stukken = .moet ∧ g.gevolg true = [.beslissingOverVoortzetting, .afschriftAanCollege] ∧ g.gevolg false = [] ∧
      art1_432a_hogerBeroep .college true = false ∧ art1_432a_hogerBeroep .betrokkene true = true := by decide

/-- **Trekt de gemeente zich terug, dan mag zij ook geen medische gegevens meer gebruiken**; dat mag ook anders alleen voor zover nodig. -/
theorem art1_432a_gezondheid (g : Gemeenteadvies) (n : Bool) : { g with schriftelijkIngetrokken := true }.magGezondheidsgegevens n = false ∧ g.magGezondheidsgegevens false = false ∧
    ({ schriftelijkGemeld := true, grond := .verkwistingOfSchulden } : Gemeenteadvies).magGezondheidsgegevens true = true := by
  refine ⟨by simp [Gemeenteadvies.magGezondheidsgegevens, Gemeenteadvies.magAdviseren, Gemeenteadvies.stukken, Gemeenteadvies.vanToepassing], by simp [Gemeenteadvies.magGezondheidsgegevens], by decide⟩

vereist WetboekVanBurgerlijkeRechtsvordering art "266" voor Gemeenteadvies omdat "art. 1:432a lid 1 en 1:436 lid 1: de bevoegde rechtbank"
vereist AVG art "9" lid 2 voor Gemeenteadvies.magGezondheidsgegevens omdat "art. 1:432a lid 7: het verbod om gezondheidsgegevens te verwerken"
vereist WetboekVanBurgerlijkeRechtsvordering art "806" lid 1 voor art1_432a_hogerBeroep omdat "art. 1:432a lid 6: het hoger beroep dat het college niet heeft"

/-! ## De bewindvoerder aan het werk (art. 1:436 en 1:438–1:444) -/

/-- Art. 1:436 lid 1 en 3: wat de bewindvoerder zo spoedig mogelijk moet laten vastleggen. -/
@[artikel "1:436" 1, artikel "1:436" 3]
inductive Bewindspublicatie where
  /-- Beschrijving van de goederen, afschrift naar de griffie. -/
  | beschrijving
  /-- In de openbare registers, bij registergoederen. -/
  | openbareRegisters
  /-- In het handelsregister, bij een onderneming of een aandeel in een vennootschap onder firma. -/
  | handelsregister
  deriving DecidableEq, Repr

@[artikel "1:436" 1, artikel "1:436" 3]
def art1_436_verplicht (registergoed onderneming : Bool) : List Bewindspublicatie :=
  .beschrijving :: (if registergoed then [.openbareRegisters] else []) ++ (if onderneming then [.handelsregister] else [])

/-- Art. 1:436 lid 2 met 1:339: een verklaring volstaat in plaats van de beschrijving als het vermogen niet boven € 11.250 uitkomt en de kantonrechter niet alsnog om een beschrijving vraagt. -/
@[artikel "1:436" 2]
def art1_436_verklaringVolstaat (vermogen : Nat) (rechterVraagtBeschrijving : Bool := false) (ondertekend volgensModel : Bool := true) : Bool := art1_339_verklaringVolstaat [vermogen] rechterVraagtBeschrijving ondertekend volgensModel

/-- Art. 1:436 lid 2 met 1:363 en 1:364: loopt de zekerheid die de bewindvoerder op bevel van de kantonrechter stelde nog? -/
@[artikel "1:436" 2]
def art1_436_zekerheidLoopt (z : Zekerheidsverloop) (op : Dag) : Bool := art1_364_zekerheidLoopt z op

/-- **Wie weinig bezit, krijgt een bewind zonder boedelbeschrijving, zolang de kantonrechter er niet om vraagt.** Een gestelde zekerheid loopt tot de rekening is goedgekeurd of de vorderingen zijn verjaard. -/
theorem art1_436_klein : art1_436_verklaringVolstaat 11250 = true ∧ art1_436_verklaringVolstaat 11251 = false ∧ art1_436_verklaringVolstaat 100 true = false ∧
    art1_436_zekerheidLoopt { verlengingen := [] } 10 = true ∧ art1_436_zekerheidLoopt { eindrekeningGoedgekeurd := some 10, verlengingen := [] } 10 = false ∧
    art1_436_zekerheidLoopt { eindeVoogdij := some (Datum.nr ⟨2019, 2, 9⟩), verlengingen := [] } (Datum.nr ⟨2024, 2, 9⟩) = true ∧ art1_436_zekerheidLoopt { eindeVoogdij := some (Datum.nr ⟨2019, 2, 9⟩), verlengingen := [] } (Datum.nr ⟨2024, 2, 10⟩) = false := by decide +kernel

vereist Handelsregisterwet2007 voor art1_436_verplicht omdat "art. 1:436 lid 3: inschrijving in het handelsregister"

/-- Wat de bewindvoerder op een verzoek om medewerking deed. -/
@[artikel "1:438" 2]
inductive Bewindsmedewerking where
  | nietGevraagd
  | gegeven
  /-- Hij is "weigerachtig". -/
  | geweigerd
  deriving DecidableEq, Repr

/-- Art. 1:438: beheren doet de bewindvoerder. Beschikken kan de rechthebbende met zijn medewerking of, als hij weigert, met machtiging van de kantonrechter. -/
@[artikel "1:438" 1, artikel "1:438" 2]
def art1_438_magZelf (beschikken : Bool) (medewerking : Bewindsmedewerking) (machtiging : Bool) : Bool := beschikken && (medewerking == .gegeven || (medewerking == .geweigerd && machtiging))

/-- **Eerst de bewindvoerder vragen, dan pas de rechter.** Beheren kan de rechthebbende met geen van beide. -/
theorem art1_438_volgorde (m : Bewindsmedewerking) (r : Bool) : art1_438_magZelf true .nietGevraagd true = false ∧ art1_438_magZelf true .geweigerd true = true ∧ art1_438_magZelf true .geweigerd false = false ∧
    art1_438_magZelf true .gegeven r = true ∧ art1_438_magZelf false m r = false := by cases r <;> cases m <;> decide

/-- Wat iemand wist van het bewind of van een beperking: hij "kende" haar "of had behoren te kennen". Dat zijn de woorden van art. 1:439, 1:440, 1:442 en 1:457. -/
@[artikel "1:439" 1, artikel "1:439" 2, artikel "1:440" 1, artikel "1:442" 1, artikel "1:457" 2, artikel "1:457" 3]
def kendeOfBehoordeTeKennen (kende hadBehorenTeKennen : Bool) : Bool := kende || hadBehorenTeKennen

/-- Art. 1:439: een ongeldige handeling van de rechthebbende raakt de wederpartij of verkrijger alleen als die het bewind kende of had moeten kennen. -/
@[artikel "1:439" 1, artikel "1:439" 2]
def art1_439_tegenTeWerpen (ongeldig kendeOfHadMoetenKennen : Bool) : Bool := ongeldig && kendeOfHadMoetenKennen

/-- Art. 1:438 en 1:439: houdt de wederpartij wat de rechthebbende zelf verkocht? Een goed buiten het bewind verkoopt hij vrij. -/
@[artikel "1:438" 1, artikel "1:438" 2, artikel "1:439" 1, artikel "1:439" 2]
def art1_439_verkoopHoudtStand (goed : Bewindsgoed) (medewerking : Bewindsmedewerking) (machtiging kendeOfHadMoetenKennen : Bool) : Bool :=
  !art1_439_tegenTeWerpen (goed.onderBewind && !art1_438_magZelf true medewerking machtiging) kendeOfHadMoetenKennen

/-- **Wie een schilderij onder bewind koopt van de eigenaar zelf, houdt het alleen als hij van het bewind niet hoefde te weten.** Ook wie het niet wist maar had moeten weten, staat met lege handen. -/
theorem art1_439_schilderij (g : Bewindsgoed) (k : Bool) : art1_439_verkoopHoudtStand ⟨true, false, false, false⟩ .nietGevraagd false (kendeOfBehoordeTeKennen false false) = true ∧
    art1_439_verkoopHoudtStand ⟨true, false, false, false⟩ .nietGevraagd false (kendeOfBehoordeTeKennen false true) = false ∧ art1_439_verkoopHoudtStand g .gegeven false k = true ∧
    (g.onderBewind = false → art1_439_verkoopHoudtStand g .geweigerd false k = true) := by
  refine ⟨by decide, by decide, by simp [art1_439_verkoopHoudtStand, art1_438_magZelf, art1_439_tegenTeWerpen], fun h => by simp [art1_439_verkoopHoudtStand, art1_439_tegenTeWerpen, h]⟩

/-- Art. 1:440: een schuld uit een handeling "tijdens het bewind" die de rechthebbende zonder medewerking of machtiging verrichtte met wie van het bewind wist of moest weten, is niet te verhalen op goederen onder bewind, ook niet na het einde. Bij bewind over alles ook niet op
goederen die er ten tijde van de handeling niet onder vielen. `volgens438`: in overeenstemming met art. 1:438 lid 2. `goedOnderBewind`: ook na het einde van het bewind telt een goed dat eronder stond. -/
@[artikel "1:440" 1, artikel "1:440" 2]
def art1_440_verhaal (tijdensBewind volgens438 kendeOfHadMoetenKennen goedOnderBewind bewindOverAlles : Bool) : Bool :=
  !tijdensBewind || volgens438 || !kendeOfHadMoetenKennen || !(goedOnderBewind || bewindOverAlles)

/-- **Een schuld van voor het bewind blijft op alles verhaalbaar**, ook al weet de schuldeiser nu van het bewind. Een nieuwe schuld niet, tenzij de rechthebbende haar volgens art. 1:438 maakte. -/
theorem art1_440_oudeSchuld (v k g a : Bool) : art1_440_verhaal false v k g a = true ∧ art1_440_verhaal true false true true a = false ∧ art1_440_verhaal true false true false false = true ∧ art1_440_verhaal true false true g true = false ∧
    art1_440_verhaal true (art1_438_magZelf true .gegeven false) k g a = true := by simp [art1_440_verhaal, art1_438_magZelf]

/-- Handelingen waarvoor de bewindvoerder toestemming of machtiging nodig heeft. -/
@[artikel "1:441" 2]
inductive Bewindshandeling where
  /-- Onder a: beschikken, tenzij een gewone beheersdaad of op rechterlijk bevel. Anders dan bij de voogd is er geen uitzondering voor geld. -/
  | beschikken (beheersdaadOfBevel : Bool)
  /-- Onder b. -/
  | aannemenMetLast
  /-- Onder c. -/
  | lenenOfBorg
  /-- Onder d. -/
  | onverdeeldAfspreken
  /-- Onder e; `waarde` in hele euro's, naar boven afgerond, zodat € 700,50 boven de grens komt; `rv87`: een schikking ter zitting. -/
  | schikken (waarde : Nat) (rv87 : Bool)
  /-- Onder f: door de kantonrechter aangewezen (ook art. 1:433 lid 2). -/
  | aangewezen
  /-- Lid 4: een verdeling, ook op rechterlijk bevel. -/
  | verdelen
  | overig
  deriving DecidableEq, Repr

@[artikel "1:441" 1, artikel "1:441" 2, artikel "1:441" 4]
def Bewindshandeling.toestemmingNodig : Bewindshandeling → Bool
  | .beschikken gewoon => !gewoon
  | .schikken waarde rv87 => !(rv87 || decide (waarde ≤ 700))
  | .overig => false
  | _ => true

/-- Wie toestemming of machtiging geeft (art. 1:441 lid 2, 1:443 en 1:456). -/
@[artikel "1:441" 2, artikel "1:443", artikel "1:456"]
inductive Goedkeuring where
  | rechthebbende
  | kantonrechter
  deriving DecidableEq, Repr

/-- Wie aan de beurt is: de rechthebbende, "of, indien deze daartoe niet in staat of weigerachtig is", de kantonrechter. -/
@[artikel "1:441" 2, artikel "1:443", artikel "1:456"]
def Goedkeuring.vanWie (rechthebbendeKanEnWil : Bool) : Goedkeuring := if rechthebbendeKanEnWil then .rechthebbende else .kantonrechter

/-- Art. 1:441 lid 2: mag de bewindvoerder dit, gezien de toestemming of machtiging die hij heeft? -/
@[artikel "1:441" 2]
def art1_441_mag (h : Bewindshandeling) (g : Option Goedkeuring) (rechthebbendeKanEnWil : Bool) : Bool := !h.toestemmingNodig || g == some (Goedkeuring.vanWie rechthebbendeKanEnWil)

/-- Waarvoor een doorlopende machtiging geldt: soorten "handelingen als in het vorige lid bedoeld", dus lid 2 onder a tot en met f. Gekozen lezing: een verdeling (lid 4) hoort daar niet bij en vraagt telkens toestemming of machtiging. Andere lezing: wel, omdat lid 4 naar lid 2 verwijst. -/
@[artikel "1:441" 3]
inductive Machtigingssoort where
  | beschikken
  | aannemenMetLast
  | lenenOfBorg
  | onverdeeldAfspreken
  /-- Schikken, zo nodig tot en met een bedrag dat de kantonrechter als voorwaarde stelt. -/
  | schikken (hoogstens : Option Nat)
  | aangewezen
  deriving DecidableEq, Repr

/-- Valt deze handeling onder die soort? -/
@[artikel "1:441" 3]
def Machtigingssoort.omvat : Machtigingssoort → Bewindshandeling → Bool
  | .beschikken, .beschikken _ | .aannemenMetLast, .aannemenMetLast | .lenenOfBorg, .lenenOfBorg | .onverdeeldAfspreken, .onverdeeldAfspreken | .aangewezen, .aangewezen => true
  | .schikken hoogstens, .schikken waarde _ => hoogstens.all (waarde ≤ ·)
  | _, _ => false

/-- Art. 1:441 lid 3: een doorlopende machtiging van de kantonrechter. -/
@[artikel "1:441" 3]
structure DoorlopendeMachtiging where
  voor : List Machtigingssoort
  vanaf : Dag
  /-- Aan de voorwaarden die de kantonrechter stelde, is voldaan. -/
  voorwaardenVervuld : Bool := true
  /-- Hij kan haar "te allen tijde wijzigen of intrekken". -/
  ingetrokken : Option Dag := none
  deriving DecidableEq, Repr

/-- Lid 3: dekt de doorlopende machtiging deze handeling op deze dag? -/
@[artikel "1:441" 3]
def DoorlopendeMachtiging.dekt (m : DoorlopendeMachtiging) (h : Bewindshandeling) (op : Dag) : Bool := m.voor.any (·.omvat h) && decide (m.vanaf ≤ op) && m.voorwaardenVervuld && m.ingetrokken.all (op < ·)

/-- Lid 1–3: is de bewindvoerder tot deze handeling bevoegd? Hij vertegenwoordigt de rechthebbende "in en buiten rechte" voor zijn taak en kan "alle handelingen verrichten die aan een goed bewind bijdragen" (`voorZijnTaak`); voor die van lid 2 heeft hij toestemming of een machtiging nodig. -/
@[artikel "1:441" 1, artikel "1:441" 2, artikel "1:441" 3]
def art1_441_bevoegd (voorZijnTaak : Bool) (h : Bewindshandeling) (g : Option Goedkeuring) (rechthebbendeKanEnWil : Bool) (op : Dag) (doorlopend : Option DoorlopendeMachtiging := none) : Bool :=
  voorZijnTaak && (art1_441_mag h g rechthebbendeKanEnWil || doorlopend.any (·.dekt h op))

/-- **De bewindvoerder vraagt het eerst aan de betrokkene, de voogd altijd aan de rechter.** Zolang de rechthebbende zelf kan en wil beslissen, is er voor de kantonrechter geen rol; kan of wil hij niet, dan volstaat alleen de kantonrechter. -/
theorem art1_441_eerstRechthebbende : art1_441_mag (.beschikken false) (some .rechthebbende) true = true ∧ art1_441_mag (.beschikken false) (some .kantonrechter) true = false ∧
    art1_441_mag (.beschikken false) (some .kantonrechter) false = true ∧ art1_441_mag (.beschikken false) (some .rechthebbende) false = false ∧ (Voogdhandeling.beschikken none).kantonrechterNodig = true ∧ Bewindshandeling.overig.toestemmingNodig = false := by decide

/-- **Met een doorlopende machtiging hoeft de bewindvoerder niet elke keer terug naar de rechter**, tot die haar intrekt. Wat niet aan het bewind bijdraagt, mag hij nooit. -/
theorem art1_441_doorlopend (h : Bewindshandeling) (g : Option Goedkeuring) (k : Bool) (op : Dag) (d : Option DoorlopendeMachtiging) : art1_441_bevoegd false h g k op d = false ∧
    (let m : DoorlopendeMachtiging := { voor := [.beschikken], vanaf := 10, ingetrokken := some 20 }
     [art1_441_bevoegd true (.beschikken false) none true 9 (some m), art1_441_bevoegd true (.beschikken false) none true 19 (some m), art1_441_bevoegd true (.beschikken false) none true 20 (some m),
        art1_441_bevoegd true .lenenOfBorg none true 19 (some m), art1_441_bevoegd true (.beschikken false) none true 19 (some { m with voorwaardenVervuld := false })] = [false, true, false, false, false]) :=
  ⟨rfl, by decide⟩

/-- **Mag de bewindvoerder doorlopend schikken tot € 1.000, dan ook voor € 900, maar niet voor € 1.001**; zonder grens voor elk bedrag. Verdelen mag hij met geen enkele doorlopende machtiging. -/
theorem art1_441_schikkenTot (w : Nat) (r : Bool) (d : DoorlopendeMachtiging) (op : Dag) : let m (h : Option Nat) : DoorlopendeMachtiging := { voor := [.schikken h], vanaf := 10 }
    (m (some 1000)).dekt (.schikken 900 false) 10 = true ∧ (m (some 1000)).dekt (.schikken 1000 false) 10 = true ∧ (m (some 1000)).dekt (.schikken 1001 false) 10 = false ∧ (m none).dekt (.schikken w r) 10 = true ∧ d.dekt .verdelen op = false := by
  refine ⟨by decide, by decide, by decide, rfl, ?_⟩
  have : d.voor.any (·.omvat .verdelen) = false := by
    rw [List.any_eq_false]
    intro x _
    cases x <;> simp [Machtigingssoort.omvat]
  simp [DoorlopendeMachtiging.dekt, this]

/-- **Beleggen als gewone beheersdaad kan de bewindvoerder zonder toestemming, de voogd niet.** Art. 1:441 kent geen tegenhanger van art. 1:350 lid 2; het moet wel doelmatig zijn. Is de belegging meer dan een gewone beheersdaad, dan valt zij onder a en is er wel toestemming nodig. Voor
de curator: `art1_386_beleggen`. -/
theorem art1_441_beleggen : (Bewindshandeling.beschikken true).toestemmingNodig = false ∧ (Bewindshandeling.beschikken false).toestemmingNodig = true ∧ (Voogdhandeling.beleggen {}).kantonrechterNodig = true := by decide

/-- Art. 1:441 lid 4 met art. 3:183 lid 1: hoe de bewindvoerder aan een verdeling meedoet. Met de toestemming of machtiging "overeenkomstig het tweede lid" telt hij als iemand met vrij beheer. -/
@[artikel "1:441" 4]
def art1_441_deelname (g : Option Goedkeuring) (rechthebbendeKanEnWil : Bool) : Deelname := .bewindvoerder (art1_441_mag .verdelen g rechthebbendeKanEnWil)

/-- **Met machtiging verdeelt de bewindvoerder een erfenis zonder notaris; voor een kind is die wel nodig.** Zonder toestemming of machtiging kan de bewindvoerder het ook niet. -/
theorem art1_441_verdeling : vereisteVerdelingsvorm [.vrijBeheer, art1_441_deelname (some .kantonrechter) false] = .vormvrij ∧ vereisteVerdelingsvorm [.vrijBeheer, .zonderVrijBeheer] = .notarieelMetGoedkeuring ∧
    vereisteVerdelingsvorm [.vrijBeheer, art1_441_deelname none true] = .notarieelMetGoedkeuring := by decide

/-- Wie voor de rechthebbende optreedt. -/
@[artikel "1:441" 4, artikel "1:441" 5]
inductive Bewindspartij where
  | rechthebbende
  | bewindvoerder
  /-- Art. 3:181: door de kantonrechter benoemd voor de verdeling. -/
  | onzijdigPersoon
  deriving DecidableEq, Repr

/-- Art. 1:441 lid 4, eerste zin: de verdeling vorderen kan alleen de bewindvoerder, "met uitsluiting van de rechthebbende"; daar is geen toestemming voor nodig. -/
@[artikel "1:441" 4]
def art1_441_verdelingVorderen (p : Bewindspartij) : Bool := p == .bewindvoerder

/-- Lid 4, tweede en derde zin: wie de rechthebbende bij de verdeling zelf vertegenwoordigt. De kantonrechter kan "in plaats van machtiging te verlenen" een onzijdig persoon benoemen. `none`: nog niemand. -/
@[artikel "1:441" 4]
def art1_441_bijVerdeling (g : Option Goedkeuring) (rechthebbendeKanEnWil onzijdigPersoonBenoemd : Bool) : Option Bewindspartij :=
  if onzijdigPersoonBenoemd then some .onzijdigPersoon else if art1_441_mag .verdelen g rechthebbendeKanEnWil then some .bewindvoerder else none

/-- **Verdeling eisen kan de bewindvoerder alleen, meedoen aan de verdeling niet**, en de rechthebbende kan haar niet zelf eisen. -/
theorem art1_441_vorderenEnVerdelen (g : Option Goedkeuring) (k : Bool) : art1_441_verdelingVorderen .bewindvoerder = true ∧ art1_441_verdelingVorderen .rechthebbende = false ∧ art1_441_bijVerdeling none k false = none ∧
    art1_441_bijVerdeling (some .rechthebbende) true false = some .bewindvoerder ∧ art1_441_bijVerdeling g k true = some .onzijdigPersoon := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 1:441 lid 5: alleen de bewindvoerder kan een erfenis aanvaarden, "met uitsluiting van de rechthebbende", en zuiver alleen met toestemming van de rechthebbende; de kantonrechter kan die niet geven. -/
@[artikel "1:441" 5]
def art1_441_aanvaarden (p : Bewindspartij) (zuiver toestemmingRechthebbende : Bool) : Bool := p == .bewindvoerder && (!zuiver || toestemmingRechthebbende)

/-- **Wie onder bewind staat, kan een erfenis niet zelf aanvaarden, maar wel tegenhouden dat het zuiver gebeurt.** -/
theorem art1_441_erfenis (z t : Bool) : art1_441_aanvaarden .rechthebbende z t = false ∧ art1_441_aanvaarden .bewindvoerder true false = false ∧ art1_441_aanvaarden .bewindvoerder true true = true ∧ art1_441_aanvaarden .bewindvoerder false t = true := by
  cases z <;> cases t <;> decide

/-- Art. 1:442 lid 2, eerste zin (en 1:455): de rechthebbende staat in voor de schulden uit rechtshandelingen die de bewindvoerder "in zijn hoedanigheid in naam van de rechthebbende" verricht. Voor diens fouten geldt daarnaast art. 6:172 (`Samenhang/FoutVanVertegenwoordiger.lean`). -/
@[artikel "1:442" 2]
def art1_442_aansprakelijk (inHoedanigheid inNaamVanRechthebbende : Bool) : Bool := inHoedanigheid && inNaamVanRechthebbende

/-- Art. 1:442 lid 2, tweede zin: hoeft hij zijn overige vermogen niet aan te spreken? Als hij goederen onder bewind aanwijst "die voor de schuld voldoende verhaal bieden". -/
@[artikel "1:442" 2]
def art1_442_overigVermogenVrij (goederenAangewezen voldoendeVerhaal : Bool) : Bool := goederenAangewezen && voldoendeVerhaal

/-- Art. 1:442 lid 2: kan de schuldeiser zich op het vermogen buiten het bewind verhalen? -/
@[artikel "1:442" 2]
def art1_442_verhaalOpOverig (inHoedanigheid inNaamVanRechthebbende goederenAangewezen voldoendeVerhaal : Bool) : Bool :=
  art1_442_aansprakelijk inHoedanigheid inNaamVanRechthebbende && !art1_442_overigVermogenVrij goederenAangewezen voldoendeVerhaal

/-- **De rechthebbende staat ook met zijn vrije vermogen in voor wat de bewindvoerder koopt, tot hij genoeg goederen onder bewind aanwijst.** Koopt de bewindvoerder iets voor zichzelf, dan is het zijn schuld niet. -/
theorem art1_442_aanwijzen (a v : Bool) : art1_442_verhaalOpOverig true true false v = true ∧ art1_442_verhaalOpOverig true true true false = true ∧ art1_442_verhaalOpOverig true true true true = false ∧
    art1_442_verhaalOpOverig true false a v = false ∧ art1_442_verhaalOpOverig false true a v = false := by cases a <;> cases v <;> decide

/-- Art. 1:442 lid 1 met art. 3:66 en 3:69–3:71: bindt de handeling van de bewindvoerder de rechthebbende? Voor de wederpartij gelden de regels over volmacht (Boek 3, titel 3). Overschrijdt hij zijn bevoegdheid, dan helpt dat de rechthebbende niet tegen een wederpartij die met de beperking
"niet bekend was of had behoren te zijn" (`wederpartijKendeOfHadMoetenKennen`, zie `kendeOfBehoordeTeKennen`). -/
@[artikel "1:442" 1]
def art1_442_bindt (binnenBevoegdheid wederpartijKendeOfHadMoetenKennen : Bool) (bekrachtigd : Option Bekrachtiging := none) : Bool :=
  Vertegenwoordiging.gebonden { toereikend := binnenBevoegdheid || !wederpartijKendeOfHadMoetenKennen, bekrachtigd := bekrachtigd }

/-- **Verkoopt de bewindvoerder het huis zonder toestemming, dan is een koper die dat had moeten weten zijn koop kwijt**, ook als hij het niet wist. Wie het niet hoefde te weten, houdt haar. -/
theorem art1_442_hadMoetenWeten (op : Dag) : let bevoegd := art1_441_bevoegd true (.beschikken false) none true op
    art1_442_bindt bevoegd (kendeOfBehoordeTeKennen false true) = false ∧ art1_442_bindt bevoegd (kendeOfBehoordeTeKennen true false) = false ∧ art1_442_bindt bevoegd (kendeOfBehoordeTeKennen false false) = true := by
  simp only [art1_441_bevoegd, Option.any_none, Bool.or_false]; decide

/-- Art. 1:443 en 1:456: voor hij procedeert kan de bewindvoerder of mentor zich laten machtigen. Dat hoeft niet; anders dan de voogd (art. 1:349) is hij zonder machtiging ontvankelijk. -/
@[artikel "1:443", artikel "1:456"]
def art1_443_ontvankelijk (_gemachtigd : Bool) : Bool := true

/-- Art. 1:443 en 1:456: is hij door deze machtiging "te zijner verantwoording" gedekt? Zij komt van de betrokkene; de kantonrechter is pas aan de beurt als die "daartoe niet in staat of weigerachtig is". -/
@[artikel "1:443", artikel "1:456"]
def art1_443_gedekt (g : Option Goedkeuring) (betrokkeneKanEnWil : Bool) : Bool := g == some (Goedkeuring.vanWie betrokkeneKanEnWil)

/-- **Een bewindvoerder of mentor kan zonder machtiging procederen, maar dan op eigen risico.** Een machtiging van de kantonrechter dekt hem niet als de betrokkene zelf kon en wilde beslissen. -/
theorem art1_443_volgorde (k : Bool) : art1_443_ontvankelijk false = true ∧ art1_443_gedekt none k = false ∧ art1_443_gedekt (some .kantonrechter) true = false ∧ art1_443_gedekt (some .kantonrechter) false = true ∧ art1_443_gedekt (some .rechthebbende) true = true ∧
    art1_349_ontvankelijk false false = false := by cases k <;> decide

/-- Art. 1:444 en 1:454 lid 2: aansprakelijk bij tekortschieten in de zorg van een goed bewindvoerder of mentor, tenzij het hem niet is toe te rekenen. Voor de zorg geldt dat ook voor een curator (art. 1:381 lid 4). -/
@[artikel "1:444", artikel "1:454" 2, artikel "1:381" 4]
def beschermerAansprakelijk (schietTekort toerekenbaar : Bool) : Bool := schietTekort && toerekenbaar

/-! ## Rekening en loon (art. 1:445–1:448) -/

/-- Aan wie rekening of verslag wordt gedaan. -/
@[artikel "1:383" 11, artikel "1:445" 1, artikel "1:445" 2, artikel "1:459" 4]
inductive Verantwoordingsontvanger where
  | betrokkene
  | kantonrechter
  /-- De nieuwe bewindvoerder, curator of mentor. -/
  | opvolger
  deriving DecidableEq, Repr

/-- Art. 1:445 lid 2: de rekening gaat naar de kantonrechter als de rechthebbende haar niet kan opnemen of onzeker is wie hij is. -/
@[artikel "1:445" 2]
def art1_445_aanKantonrechter (rechthebbendeKanOpnemen bekendWieRechthebbendeIs : Bool) : Bool := !rechthebbendeKanOpnemen || !bekendWieRechthebbendeIs

/-- Wanneer de bewindvoerder rekening aflegt. -/
@[artikel "1:445" 1]
inductive Rekeningmoment where
  | periodiek
  | eindeBewind
  /-- Het bewind gaat door met een ander. -/
  | eindeTaak
  deriving DecidableEq, Repr

/-- Art. 1:445 lid 1 en 2: aan wie. Jaarlijks en aan het einde van het bewind aan de rechthebbende (of de kantonrechter), aan het einde van zijn taak aan zijn opvolger. -/
@[artikel "1:445" 1, artikel "1:445" 2]
def Rekeningmoment.ontvanger (m : Rekeningmoment) (rechthebbendeKanOpnemen bekendWieRechthebbendeIs : Bool) : Verantwoordingsontvanger := match m with
  | .eindeTaak => .opvolger
  | .periodiek | .eindeBewind => if art1_445_aanKantonrechter rechthebbendeKanOpnemen bekendWieRechthebbendeIs then .kantonrechter else .betrokkene

/-- Art. 1:445 lid 1: de rekening is jaarlijks, "tenzij andere tijdstippen zijn bepaald". -/
@[artikel "1:445" 1]
def art1_445_rekeningVoor (vorige : Dag) (andersBepaald : Option Dag := none) : Dag := andersBepaald.getD (Kalender.jarenLater vorige 1)

/-- Art. 1:445 lid 3: wat de kantonrechter over de periodieke rekening bepaalde. -/
@[artikel "1:445" 3]
inductive Rekeningvrijstelling where
  | geen
  /-- Niet meer ten overstaan van hem. -/
  | vrijgesteld
  /-- Alleen "om een door hem te bepalen aantal jaren" ten overstaan van hem. -/
  | eensPer (jaren : Nat)
  deriving DecidableEq, Repr

/-- Art. 1:445 lid 1 en 3: moet deze rekening "ten overstaan van de kantonrechter"? `jaar`: het hoeveelste jaar van het bewind. De vrijstelling raakt alleen de periodieke rekening. -/
@[artikel "1:445" 1, artikel "1:445" 3]
def art1_445_tenOverstaanVanRechter (m : Rekeningmoment) (v : Rekeningvrijstelling) (jaar : Nat) : Bool := match m, v with
  | .periodiek, .vrijgesteld => false
  | .periodiek, .eensPer n => jaar % n == 0
  | _, _ => true

/-- **Een vrijgestelde bewindvoerder moet nog elk jaar rekening afleggen aan de rechthebbende, alleen niet meer bij de rechter.** Bij het einde moet hij weer naar de rechter. -/
theorem art1_445_vrijstelling (j : Nat) (v : Rekeningvrijstelling) : art1_445_tenOverstaanVanRechter .periodiek .vrijgesteld j = false ∧ Rekeningmoment.periodiek.ontvanger true true = .betrokkene ∧ Rekeningmoment.periodiek.ontvanger false true = .kantonrechter ∧
    art1_445_tenOverstaanVanRechter .eindeBewind v j = true ∧ [1, 2, 3, 4, 5, 6].map (art1_445_tenOverstaanVanRechter .periodiek (.eensPer 3)) = [false, false, true, false, false, true] ∧
    Rekeningmoment.eindeTaak.ontvanger true true = .opvolger ∧ art1_445_rekeningVoor (Datum.nr ⟨2024, 2, 9⟩) = Datum.nr ⟨2025, 2, 9⟩ := by
  refine ⟨rfl, rfl, rfl, by cases v <;> rfl, by decide, rfl, by decide +kernel⟩

/-- Art. 1:445 lid 2, tweede zin: kan de rechthebbende na het einde van het bewind "nogmaals over dezelfde tijdsruimte" rekening vragen, al keurde de kantonrechter haar goed? Ja, voor zover dat niet onredelijk is. -/
@[artikel "1:445" 2]
def art1_445_opnieuwVragen (bewindGeeindigd onredelijk : Bool) : Bool := bewindGeeindigd && !onredelijk

/-- Art. 1:445 lid 5: het "aangaande de voogdijrekening" bepaalde geldt "voor het overige". Hier de verjaring van vorderingen over het bewind (art. 1:377): vijf jaar na de dag waarop de taak van deze bewindvoerder eindigt, ook als het bewind met een ander doorgaat, want art. 1:377
rekent vanaf het einde van de voogdij "van laatstgenoemde", de voogd zelf. Zij verjaren niet zolang zijn eindrekening niet is gesloten (art. 3:321 lid 1 onder c en lid 2, `verlengingen`). -/
@[artikel "1:445" 5]
def art1_445_vorderingVerjaard (eindeTaak op : Dag) (stuitingen : List Stuiting) (verlengingen : List Verlenging) : Bool := art1_377_verjaard eindeTaak op stuitingen verlengingen

/-- Art. 1:445 lid 5 met 1:375: een kwijting die de rechthebbende geeft voordat er rekening is afgelegd, is vernietigbaar. -/
@[artikel "1:445" 5]
def art1_445_kwijtingVernietigbaar (a : Voogdafspraak) (beroepDoorRechthebbende : Bool) : Bool := art1_375_vernietigbaar a beroepDoorRechthebbende

/-- **De termijn voor vorderingen loopt per bewindvoerder**: gaat het bewind door met een opvolger, dan verjaart de vordering op de eerste vijf jaar na diens vertrek als zijn eindrekening is gesloten. Is zij dat nooit, dan verjaart die niet; na een stuiting loopt een nieuwe termijn. -/
theorem art1_445_opvolger : let eersteWeg := Datum.nr ⟨2018, 2, 8⟩; let bewindVoorbij := Datum.nr ⟨2023, 1, 1⟩; let nu := Datum.nr ⟨2024, 2, 9⟩
    let grond (weg : Dag) (gesloten : Option Dag) : List Verlenging := [{ grond := .bewindvoerder true, van := Datum.nr ⟨2015, 1, 1⟩, tot := some weg, eindrekening := gesloten }]
    art1_445_vorderingVerjaard eersteWeg nu [] (grond eersteWeg (some (eersteWeg + 60))) = true ∧ art1_445_vorderingVerjaard eersteWeg nu [] (grond eersteWeg none) = false ∧
      art1_445_vorderingVerjaard bewindVoorbij nu [] (grond bewindVoorbij (some (bewindVoorbij + 60))) = false ∧
      art1_445_vorderingVerjaard eersteWeg nu [{ op := Datum.nr ⟨2022, 1, 1⟩, gevolg := .nieuweTermijn (Datum.nr ⟨2022, 1, 1⟩) }] (grond eersteWeg (some (eersteWeg + 60))) = false := by decide +kernel

/-- **Wie weer voor zichzelf zorgt, kan alsnog uitleg vragen over de jaren onder bewind**, ook over een rekening die de rechter goedkeurde. Zijn vordering verjaart na vijf jaar als de eindrekening is gesloten; is zij dat nooit, dan verjaart die niet. -/
theorem art1_445_achteraf (o : Bool) : art1_445_opnieuwVragen true false = true ∧ art1_445_opnieuwVragen false o = false ∧ art1_445_opnieuwVragen true true = false ∧ art1_445_kwijtingVernietigbaar { op := 10 } true = true ∧
    art1_445_vorderingVerjaard (Datum.nr ⟨2018, 2, 8⟩) (Datum.nr ⟨2024, 2, 9⟩) [] [] = true ∧ art1_445_vorderingVerjaard (Datum.nr ⟨2020, 2, 8⟩) (Datum.nr ⟨2024, 2, 9⟩) [] [] = false ∧
    (let verjaard (gesloten : Option Dag) := art1_445_vorderingVerjaard (Datum.nr ⟨2018, 2, 8⟩) (Datum.nr ⟨2024, 2, 9⟩) [] [{ grond := .bewindvoerder true, van := Datum.nr ⟨2015, 1, 1⟩, tot := some (Datum.nr ⟨2018, 2, 8⟩), eindrekening := gesloten }]; verjaard (some (Datum.nr ⟨2018, 5, 1⟩)) = true ∧ verjaard none = false) := by
  refine ⟨rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Art. 1:445 lid 5 met 1:358: mag de bewindvoerder deze uitgave in rekening brengen? Loon alleen als het hem volgens art. 1:447 toekomt (`toegekend`). -/
@[artikel "1:445" 5]
def art1_445_uitgaveMag (u : Voogduitgave) : Bool := u.mag

/-- Art. 1:445 lid 5 met 1:359 lid 3: legt een van twee bewindvoerders de rekening alleen over, dan heeft de ander twee maanden voor bezwaren. -/
@[artikel "1:445" 5]
def art1_445_bezwaarTot (afschriftOntvangen : Dag) : Option Dag := art1_359_bezwaarTot afschriftOntvangen

/-- Art. 1:445 lid 5 met 1:360 lid 3: welk deel van de kosten van een onderzoek door deskundigen komt voor de bewindvoerder? Bij slecht bewind zoveel als de kantonrechter oplegt. -/
@[artikel "1:445" 5]
def art1_445_kostenVoorBewindvoerder (slechtBewind : Bool) (kosten opgelegd : Nat) : Nat := art1_360_kostenVoorVoogd slechtBewind kosten opgelegd

/-- Art. 1:445 lid 5 met 1:362: tot welk bedrag de kantonrechter de bewindvoerder kan veroordelen wegens schade die uit de rekening blijkt, op verzoek van de andere bewindvoerder (`.andereVoogd`) of ambtshalve. -/
@[artikel "1:445" 5]
def art1_445_veroordeling (door : Rekeninginitiatief) (slechtBewind : Bool) (schadeBlijkensRekening : Nat) : Nat := art1_362_veroordeling door slechtBewind schadeBlijkensRekening

/-- Art. 1:445 lid 5 met 1:372: welk deel van de kosten van de eindrekening elk draagt. `.minderjarige` is hier de rechthebbende. Of diens ouders ook bij een meerderjarige aan de beurt komen, zegt de wet niet; de volgorde is letterlijk overgenomen. -/
@[artikel "1:445" 5]
def art1_445_rekeningkosten (kosten verhaalbaarOpRechthebbende verhaalbaarOpOuders : Nat) : Kostendrager → Nat := art1_372_kosten kosten verhaalbaarOpRechthebbende verhaalbaarOpOuders

/-- Art. 1:445 lid 5 met 1:376: draagt wat de rechthebbende de bewindvoerder schuldig blijft rente? -/
@[artikel "1:445" 5]
def art1_445_rente (rekeningGesloten inVerzuim : Bool) : Bool := art1_376_rente rekeningGesloten inVerzuim

/-- **Een voorschot van de bewindvoerder kost de rechthebbende geen rente zolang de rekening niet is gesloten**, en loon dat hem niet toekomt mag hij niet boeken. De kosten van de eindrekening draagt eerst de rechthebbende; die van een onderzoek kunnen bij slecht bewind voor de bewindvoerder zijn. -/
theorem art1_445_overig (v : Bool) (o s : Nat) : art1_445_rente false v = false ∧ art1_445_rente true true = true ∧ art1_445_uitgaveMag (.loon false) = false ∧ art1_445_uitgaveMag .verantwoord = true ∧ art1_445_rekeningkosten 1000 1000 o .minderjarige = 1000 ∧
    art1_445_kostenVoorBewindvoerder true 1000 500 = 500 ∧ art1_445_kostenVoorBewindvoerder false 1000 500 = 0 ∧ art1_445_veroordeling .ambtshalve true s = s ∧ art1_445_veroordeling .ambtshalve false s = 0 ∧ art1_445_bezwaarTot (Datum.nr ⟨2024, 2, 9⟩) = some (Datum.nr ⟨2024, 4, 9⟩) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩

/-- Art. 1:446 lid 1 en 3: wat bij de periodieke rekening wordt uitgekeerd: de netto-opbrengst na aftrek van de beloning. Gaat de rekening naar de kantonrechter (`art1_445_aanKantonrechter`), dan blijft de opbrengst onder het bewind "totdat" de rechthebbende haar kan ontvangen of vaststaat wie hij
is (`beletselVoorbij`). In beide gevallen kan de kantonrechter anders bepalen. In hele euro's. -/
@[artikel "1:446" 1, artikel "1:446" 3]
def art1_446_uitkering (nettoVruchten beloning : Nat) (aanKantonrechter : Bool := false) (andersBepaald : Option Nat := none) (beletselVoorbij : Bool := false) : Nat := andersBepaald.getD (if aanKantonrechter && !beletselVoorbij then 0 else nettoVruchten - beloning)

/-- **Is de rechthebbende dement, dan blijft de rente onder het bewind**, tenzij de kantonrechter anders bepaalt. Kan hij de rekening wel opnemen, dan krijgt hij haar, min de beloning die de regeling toelaat. -/
theorem art1_446_dement (b : Nat) : art1_446_uitkering 1000 200 (art1_445_aanKantonrechter false true) = 0 ∧ art1_446_uitkering 1000 200 (art1_445_aanKantonrechter true false) = 0 ∧
    art1_446_uitkering 1000 (beschermersbeloning 900 200) (art1_445_aanKantonrechter true true) = 800 ∧ art1_446_uitkering 1000 200 (art1_445_aanKantonrechter false true) (some 500) = 500 ∧
    beschermersbeloning b 200 ≤ 200 := ⟨by decide, by decide, by decide, by decide, Nat.min_le_right _ _⟩

/-- Art. 1:446 lid 1, tweede zin: op welke dagen wordt uitgekeerd: bij de rekening, of op andere tijdstippen die de kantonrechter "op verzoek van de rechthebbende" vaststelt. -/
@[artikel "1:446" 1]
def art1_446_dagen (rekeningen : List Dag) (verzoekVanRechthebbende : Bool) (vastgesteld : Option (List Dag)) : List Dag := if verzoekVanRechthebbende then vastgesteld.getD rekeningen else rekeningen

/-- Art. 1:446 lid 2 en 3: aan wie de bewindvoerder bij zijn eindrekening nu alle goederen afdraagt: aan wie na hem het beheer heeft (`na`). `none`: nog niet, omdat hij de afdracht opschort tot zijn saldo is betaald, of omdat de rekening naar de kantonrechter gaat; dan houdt hij ze onder zijn
bewind, tenzij de kantonrechter anders bepaalt, "totdat" de rechthebbende ze kan ontvangen of vaststaat wie hij is (`beletselVoorbij`). -/
@[artikel "1:446" 2, artikel "1:446" 3]
def art1_446_afdragenAan (na : Option Bewindspartij) (openstaandSaldo : Nat) (schortOp aanKantonrechter rechterBepaaltAnders : Bool) (beletselVoorbij : Bool := false) : Option Bewindspartij :=
  if (schortOp && openstaandSaldo != 0) || (aanKantonrechter && !rechterBepaaltAnders && !beletselVoorbij) then none else na

/-- **De bewindvoerder mag de goederen vasthouden tot zijn rekening is betaald**, maar niet als hij niets te goed heeft. Een maandelijkse uitkering kan alleen de rechthebbende vragen. -/
theorem art1_446_afdracht (n : Option Bewindspartij) (s : Nat) (o r : Bool) (d m : List Dag) : art1_446_afdragenAan n (s + 1) true false r = none ∧ art1_446_afdragenAan n 0 true false r = n ∧ art1_446_afdragenAan n s o true false = none ∧
    art1_446_afdragenAan n s false false r = n ∧ art1_446_dagen d true (some m) = m ∧ art1_446_dagen d false (some m) = d := by simp [art1_446_afdragenAan, art1_446_dagen]

/-- **Knapt de rechthebbende op nadat de rekening naar de kantonrechter ging, dan krijgt hij de opbrengst en zijn goederen alsnog**; tot dan blijven zij onder het bewind. Een onbetaald saldo mag de bewindvoerder ook dan nog afwachten. -/
theorem art1_446_hersteld (v b s : Nat) (n : Option Bewindspartij) (r : Bool) : art1_446_uitkering v b true none true = v - b ∧ art1_446_uitkering v b true = 0 ∧ art1_446_afdragenAan n s false true r true = n ∧ art1_446_afdragenAan n s false true false = none ∧
    art1_446_afdragenAan n (s + 1) true true r true = none := by simp [art1_446_uitkering, art1_446_afdragenAan]

/-- Wat de kantonrechter kan doen als hij de vertegenwoordiger om een van deze redenen ontslaat. -/
@[artikel "1:448" 5]
inductive Ontslagbevoegdheid where
  /-- Bepalen dat er geen verdere rekening en verantwoording hoeft te komen. -/
  | geenVerdereRekening
  /-- De administratie en alle goederen van de betrokkene in beslag nemen. -/
  | beslag
  /-- Een plaats betreden; `voorBeslag`: om dat beslag te leggen ("daartoe"). -/
  | plaatsBetreden (voorBeslag : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:448 lid 5: alleen "in geval van ontslag" wegens gewichtige redenen of omdat hij niet meer aan de eisen voldoet. Het geldt ook voor de curator (art. 1:385 lid 1 onder d); art. 1:461 kent het voor de mentor niet. -/
@[artikel "1:448" 5, artikel "1:385" 1]
def Ontslagbevoegdheid.mag (o : Ontslagbevoegdheid) (m : Beschermingsmaatregel) (ontslagen wegensGewichtigeRedenen wegensNietMeerVoldoen : Bool) : Bool :=
  m != .mentorschap && ontslagen && (wegensGewichtigeRedenen || wegensNietMeerVoldoen) && match o with
    | .geenVerdereRekening | .beslag => true
    | .plaatsBetreden voorBeslag => voorBeslag

/-- **Pas na het ontslag kan de kantonrechter de administratie ophalen, desnoods bij de bewindvoerder thuis**; bij een mentor kan dat niet, en ook niet als een bewindvoerder zelf wilde stoppen. -/
theorem art1_448_beslag (o : Ontslagbevoegdheid) (g n : Bool) : o.mag .bewind false g n = false ∧ o.mag .bewind true false false = false ∧ o.mag .mentorschap true g n = false ∧
    [Ontslagbevoegdheid.geenVerdereRekening, .beslag, .plaatsBetreden true, .plaatsBetreden false].map (·.mag .curatele true false true) = [true, true, true, false] := by
  refine ⟨rfl, rfl, rfl, by decide⟩

end Wetgeving.BurgerlijkWetboek
