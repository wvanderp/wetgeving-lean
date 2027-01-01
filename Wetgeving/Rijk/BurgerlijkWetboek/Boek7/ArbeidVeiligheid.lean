import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.AansprakelijkheidVoorPersonen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Schadevergoeding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidAlgemeen

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 6: veilig werk en schade van de werknemer (art. 7:658)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Bedragen in centen. Wat de Arbeidsomstandighedenwet hierover zegt, staat in `Arbeidsomstandighedenwet/Samenhang/BurgerlijkWetboek.lean`.

**Lezingen.**
1. *Alles of niets (lid 2).* Is de werkgever aansprakelijk, dan betaalt hij de hele schade; gewone onvoorzichtigheid van de werknemer verlaagt haar niet. Andere lezing: dan geldt art. 6:101, en deelt de werknemer in de schade (`art7_658_lid2_onvoorzichtig`).
2. *Wat de werkgever aantoont (lid 2).* Hij toont aan dat hij deed wat redelijkerwijs nodig was; wat nodig was, is een oordeel van de rechter. Andere lezing: ook dat iets niet nodig was, moet hij aantonen.
3. *Oorzaak (lid 2).* Kwam de schade niet door het tekort in de zorg, dan is hij volgens de tekst toch aansprakelijk: die noemt maar twee uitwegen. Andere lezing: hij mag ook aantonen dat nakomen de schade niet had voorkomen.
4. *Wie geen arbeidsovereenkomst heeft (lid 4).* Ieder die in de uitoefening van beroep of bedrijf arbeid door een ander laat verrichten. Andere lezing: alleen als die ander voor zijn veiligheid van hem afhangt zoals een werknemer, of als het werk bij het eigen bedrijf hoort.
5. *Lid 3 bij lid 4.* Ook tegenover wie geen arbeidsovereenkomst heeft, kan de aansprakelijkheid uit titel 3 van Boek 6 niet worden uitgesloten, want lid 4 verwijst naar lid 1 tot en met 3. Andere lezing: lid 4 maakt alleen de aansprakelijkheid uit lid 1 en 2 dwingend.
6. *Afwijken van iets anders (lid 3).* Over andere gronden, zoals art. 6:74, zegt lid 3 niets. Andere lezing: wie art. 6:74 uitsluit voor schade in het werk, wijkt ook van lid 2 af.
7. *Kosten van de veiligheid (lid 3).* Wie de werknemer de maatregelen van lid 1 laat nemen of betalen, zoals veiligheidsschoenen, wijkt ten nadele van hem van lid 1 af. Andere lezing: lid 1 zegt alleen wat er moet gebeuren, niet wie het betaalt; dan blijft alleen art. 44 Arbeidsomstandighedenwet.
8. *De plicht zelf bij lid 4.* Lid 4 geeft alleen de aansprakelijkheid aan wie geen arbeidsovereenkomst heeft. Dat een zzp'er zijn eigen schoenen koopt, mag dus worden afgesproken, maar de aansprakelijkheid kan niet worden uitgesloten. Andere lezing: via lid 3 is ook lid 1 zelf dwingend.
   Een uitzendkracht heeft geen arbeidsovereenkomst met de inlener, maar is voor de Arbeidsomstandighedenwet wel diens werknemer. Hij hoeft de schoenen dus niet te betalen door art. 44 van die wet, en niet door lid 3 (`art44_uitzendkracht`).

**Invoer.** Wat "redelijkerwijs nodig" is, of de schade "in de uitoefening van zijn werkzaamheden" is geleden, en wat is bewezen. De aansprakelijkheid van de werknemer tegenover de werkgever (art. 7:661) staat in `ArbeidWerknemer.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

open WetboekVanBurgerlijkeRechtsvordering (Stelling Procespartij art150_bewijslast art150_wintOpDitPunt)

/-! ## De zorg van de werkgever (art. 7:658 lid 1) -/

/-- Waarin of waarmee de werkgever arbeid doet verrichten. -/
@[artikel "7:658" 1]
inductive Arbeidsmiddel where
  | lokaal | werktuig | gereedschap
  deriving DecidableEq, Repr

/-- Wat lid 1 van de werkgever vraagt. -/
@[artikel "7:658" 1]
inductive Zorgsoort where
  | inrichten (m : Arbeidsmiddel)
  | onderhouden (m : Arbeidsmiddel)
  /-- "voor het verrichten van de arbeid zodanige maatregelen te treffen" -/
  | maatregel
  /-- "en aanwijzingen te verstrekken" -/
  | aanwijzing
  deriving DecidableEq, Repr

/-- Eén ding dat de werkgever voor de veiligheid doet. Het nummer onderscheidt bijvoorbeeld twee maatregelen. -/
@[artikel "7:658" 1]
structure Veiligheidszorg where
  soort : Zorgsoort
  nummer : Nat := 1
  deriving DecidableEq, Repr

/-- Art. 7:658 lid 1: heeft de werkgever zijn plicht vervuld? `nodig`: wat "redelijkerwijs nodig is om te voorkomen dat de werknemer in de uitoefening van zijn werkzaamheden schade lijdt"; `gedaan`: wat hij deed. -/
@[artikel "7:658" 1]
def art7_658_lid1_nagekomen (nodig gedaan : List Veiligheidszorg) : Bool := nodig.all gedaan.contains

/-- **Alles wat redelijkerwijs nodig is, en niet meer.** Een goede machine maakt een ontbrekende instructie niet goed, en een instructie niet het achterstallige onderhoud. Was er redelijkerwijs niets te doen, dan is de plicht vervuld, ook als er een ongeluk gebeurt. -/
theorem art7_658_lid1_allesNodig (nodig gedaan : List Veiligheidszorg) (z : Veiligheidszorg) : (art7_658_lid1_nagekomen nodig gedaan = true ↔ ∀ x ∈ nodig, x ∈ gedaan) ∧ (z ∈ nodig → z ∉ gedaan → art7_658_lid1_nagekomen nodig gedaan = false) ∧
    art7_658_lid1_nagekomen [] gedaan = true := by
  have h : art7_658_lid1_nagekomen nodig gedaan = true ↔ ∀ x ∈ nodig, x ∈ gedaan := by simp [art7_658_lid1_nagekomen]
  refine ⟨h, fun h1 h2 => ?_, rfl⟩
  rw [← Bool.not_eq_true, h]
  exact fun hx => h2 (hx z h1)

/-! ## Schade in het werk (art. 7:658 lid 2) -/

/-- Wat de werknemer zelf verkeerd deed. -/
@[artikel "7:658" 2]
inductive Werknemersfout where
  | geen
  /-- Gewone onvoorzichtigheid of onachtzaamheid. -/
  | onvoorzichtig
  | bewustRoekeloos
  | opzet
  deriving DecidableEq, Repr

/-- Art. 7:658 lid 2: alleen "opzet of bewuste roekeloosheid" kan de werkgever bevrijden. -/
@[artikel "7:658" 2]
def Werknemersfout.bevrijdt : Werknemersfout → Bool
  | .opzet | .bewustRoekeloos => true
  | .geen | .onvoorzichtig => false

/-- Schade van iemand die werkte, met wat er in het geding vaststaat. -/
@[artikel "7:658" 2, artikel "7:658" 4]
structure Werkschade where
  schade : Nat
  /-- Hij leed haar "in de uitoefening van zijn werkzaamheden". -/
  inHetWerk : Stelling
  /-- Wat redelijkerwijs nodig was (lid 1). -/
  nodig : List Veiligheidszorg := []
  /-- Wat de werkgever zegt te hebben gedaan. -/
  gesteld : List (Veiligheidszorg × Stelling) := []
  /-- De fout die de werkgever hem verwijt. -/
  verwijt : Werknemersfout × Stelling := (.geen, { inGeding := false, voldoendeBetwist := true })
  /-- De schade is van die fout "in belangrijke mate het gevolg". -/
  inBelangrijkeMate : Stelling := { inGeding := false, voldoendeBetwist := true }
  deriving DecidableEq, Repr

/-- Toont de werkgever, gedaagde, dit aan? Hij beroept zich op de uitweg, dus hij draagt de bewijslast (art. 150 Rv). -/
@[artikel "7:658" 2]
def werkgeverToontAan (s : Stelling) : Bool := art150_wintOpDitPunt s (art150_bewijslast .gedaagde) .gedaagde

/-- Art. 7:658 lid 2, eerste uitweg: toont de werkgever aan "dat hij de in lid 1 genoemde verplichtingen is nagekomen"? -/
@[artikel "7:658" 1, artikel "7:658" 2]
def Werkschade.zorgAangetoond (w : Werkschade) : Bool := art7_658_lid1_nagekomen w.nodig ((w.gesteld.filter fun (_, s) => werkgeverToontAan s).map (·.1))

/-- Art. 7:658 lid 2, tweede uitweg: toont hij aan dat de schade "in belangrijke mate het gevolg is van opzet of bewuste roekeloosheid van de werknemer"? -/
@[artikel "7:658" 2]
def Werkschade.eigenRoekeloosheidAangetoond (w : Werkschade) : Bool := w.verwijt.1.bevrijdt && werkgeverToontAan w.verwijt.2 && werkgeverToontAan w.inBelangrijkeMate

/-- Art. 7:658 lid 4: geldt het artikel tussen deze twee? `c`: de overeenkomst die zij met elkaar hebben, als die er is; `inBeroepOfBedrijf`: de een laat de ander "in de uitoefening van zijn beroep of bedrijf" arbeid verrichten. -/
@[artikel "7:658" 2, artikel "7:658" 4]
def art7_658_geldt (c : Option Contract) (inBeroepOfBedrijf : Bool) : Bool := c.any art7_610_arbeidsovereenkomst || inBeroepOfBedrijf

/-- Art. 7:658 lid 2 en 4: is hij aansprakelijk? Dat de schade in het werk is geleden, moet de benadeelde bewijzen; de twee uitwegen de werkgever. Een van de twee is genoeg. -/
@[artikel "7:658" 2, artikel "7:658" 4]
def Werkschade.aansprakelijk (w : Werkschade) (c : Option Contract) (inBeroepOfBedrijf : Bool) : Bool :=
  art7_658_geldt c inBeroepOfBedrijf && art150_wintOpDitPunt w.inHetWerk (art150_bewijslast .eiser) .eiser && !w.zorgAangetoond && !w.eigenRoekeloosheidAangetoond

/-- Art. 7:658 lid 2: de schadevergoeding (lezing 1). -/
@[artikel "7:658" 2, artikel "7:658" 4]
def Werkschade.vergoeding (w : Werkschade) (c : Option Contract) (inBeroepOfBedrijf : Bool) : Nat := if w.aansprakelijk c inBeroepOfBedrijf then w.schade else 0

/-- Een bewezen stelling, en een die is betwist en niet bewezen. -/
def bewezenStelling : Stelling := { inGeding := true, voldoendeBetwist := true, bewezen := true }
def onbewezenStelling : Stelling := { inGeding := true, voldoendeBetwist := true }

/-- Een gewone arbeidsovereenkomst en een gewone opdracht. -/
def voorbeelddienstverband : Contract := ⟨.werk .dienst true .onbepaald, .geld⟩
def voorbeeldzzp : Contract := ⟨.werk .dienst false .onbepaald, .geld⟩

/-- Een val van een ladder: € 10.000 schade, en een vaste ladder en een instructie waren nodig. -/
def voorbeeldval : Werkschade := { schade := 1000000, inHetWerk := bewezenStelling, nodig := [⟨.inrichten .gereedschap, 1⟩, ⟨.aanwijzing, 1⟩] }

/-- **Bij twijfel betaalt de werkgever.** Kan hij niet bewijzen dat hij de ladder in orde had én de instructie gaf, dan is hij aansprakelijk; van allebei het bewijs, dan niet. Wat de werknemer niet betwist, staat vast. Wel moet de werknemer bewijzen dat het tijdens het werk gebeurde. -/
theorem art7_658_lid2_bewijslast : let v := voorbeeldval; let a (w : Werkschade) := w.aansprakelijk (some voorbeelddienstverband) false; let met (l i : Stelling) := { v with gesteld := [(⟨.inrichten .gereedschap, 1⟩, l), (⟨.aanwijzing, 1⟩, i)] }
    a v = true ∧ a (met bewezenStelling bewezenStelling) = false ∧ a (met bewezenStelling onbewezenStelling) = true ∧ a (met onbewezenStelling bewezenStelling) = true ∧ a (met bewezenStelling { inGeding := true, voldoendeBetwist := false }) = false ∧
    a { v with inHetWerk := onbewezenStelling } = false ∧ a { v with nodig := [] } = false := by decide

/-- **Alleen opzet en bewuste roekeloosheid bevrijden de werkgever, en alleen als de schade er in belangrijke mate door komt.** Hij moet beide bewijzen. Een slordige werknemer krijgt alles. -/
theorem art7_658_lid2_roekeloos : let a (f : Werknemersfout) (b m : Stelling) := { voorbeeldval with verwijt := (f, b), inBelangrijkeMate := m }.aansprakelijk (some voorbeelddienstverband) false; let ja := bewezenStelling; let nee := onbewezenStelling
    a .opzet ja ja = false ∧ a .bewustRoekeloos ja ja = false ∧ a .onvoorzichtig ja ja = true ∧ a .geen ja ja = true ∧ a .bewustRoekeloos nee ja = true ∧ a .bewustRoekeloos ja nee = true := by decide

/-- **Eén uitweg is genoeg.** Deed de werkgever bewijsbaar alles wat nodig was, dan doet het er niet toe wat de werknemer deed. Was de werknemer bewijsbaar roekeloos, dan doet het tekort in de zorg er niet toe. -/
theorem art7_658_lid2_eenUitweg (w : Werkschade) (c : Option Contract) (b : Bool) (h : w.zorgAangetoond = true ∨ w.eigenRoekeloosheidAangetoond = true) : w.aansprakelijk c b = false ∧ w.vergoeding c b = 0 := by
  have : w.aansprakelijk c b = false := by rcases h with h | h <;> simp [Werkschade.aansprakelijk, h]
  exact ⟨this, by simp [Werkschade.vergoeding, this]⟩

/-- **Wie zelf een beetje onvoorzichtig was, krijgt toch de hele schade** (lezing 1). Volgens de andere lezing deelt hij naar art. 6:101 mee, en is het bij evenveel schuld de helft. -/
theorem art7_658_lid2_onvoorzichtig : let w := { voorbeeldval with verwijt := (.onvoorzichtig, bewezenStelling), inBelangrijkeMate := bewezenStelling }
    w.vergoeding (some voorbeelddienstverband) false = 1000000 ∧ ({ benadeelde := 1 } : EigenSchuld).vergoeding w.schade = 500000 := by decide

/-! ## Zonder arbeidsovereenkomst (art. 7:658 lid 4) -/

/-- **De inlener en het uitzendbureau zijn allebei aansprakelijk, en dus hoofdelijk** (art. 6:102): het bureau als werkgever, de inlener door lid 4. Een bedrijf betaalt ook voor een zzp'er die het inschakelt. Wie thuis een schilder laat komen, doet dat niet in beroep of bedrijf. -/
theorem art7_658_lid4_wie : let v (c : Option Contract) (bedrijf : Bool) := voorbeeldval.vergoeding c bedrijf
    v (some voorbeelddienstverband) true = 1000000 ∧ v none true = 1000000 ∧ (art6_102_verdeling 2 true).map (·.teVorderen 1000000 2) = some (1000000, 1) ∧ v (some voorbeeldzzp) true = 1000000 ∧ v (some voorbeeldzzp) false = 0 ∧ v none false = 0 ∧
    v (some voorbeelddienstverband) false = 1000000 := by decide

/-! ## Andere gronden en bedingen (art. 7:658 lid 3) -/

/-- Waarop iemand die werkt zijn vordering tegen de werkgever baseert. -/
@[artikel "7:658" 3]
inductive Werkgeversgrond where
  /-- Lid 2, of lid 4 met lid 2. -/
  | werkschade (w : Werkschade)
  /-- Een eigen onrechtmatige daad van de werkgever (art. 6:162). -/
  | eigenDaad (o : OnrechtmatigeDaad)
  /-- Een fout van een ondergeschikte, zoals een collega (art. 6:170). -/
  | foutVanCollega (v : Werkverband) (schadeDoorFout : Bool)
  /-- Een andere bepaling van titel 3 van Boek 6, zoals die over gebrekkige zaken; `aansprakelijk`: volgens die bepaling. -/
  | andereTitel3 (aansprakelijk : Bool)
  /-- Iets buiten titel 3, zoals art. 6:74. -/
  | anders (aansprakelijk : Bool)
  deriving Repr

/-- Is de werkgever op deze grond aansprakelijk, zonder beding? -/
@[artikel "7:658" 3, artikel "6:162" 1, artikel "6:170" 1]
def Werkgeversgrond.aansprakelijk (g : Werkgeversgrond) (c : Option Contract) (inBeroepOfBedrijf : Bool) : Bool := match g with
  | .werkschade w => w.aansprakelijk c inBeroepOfBedrijf
  | .eigenDaad o => o.vergoedingsplicht
  | .foutVanCollega v fout => v.aansprakelijk fout
  | .andereTitel3 a | .anders a => a

/-- Art. 7:658 lid 3: hoe dwingend is de aansprakelijkheid op deze grond? "Van de leden 1 en 2 en van hetgeen titel 3 van Boek 6 … bepaalt over de aansprakelijkheid van de werkgever kan niet ten nadele van de werknemer worden afgeweken". Geldt art. 7:658 niet tussen partijen, of is het een andere grond, dan verbiedt dit lid niets. -/
@[artikel "7:658" 3, artikel "7:658" 4]
def Werkgeversgrond.dwang (g : Werkgeversgrond) (c : Option Contract) (inBeroepOfBedrijf : Bool) : Arbeidsdwang := match g with
  | .anders _ => .regelend
  | _ => if art7_658_geldt c inBeroepOfBedrijf then .nooitTenNadele else .regelend

/-- Een beding over veilig werk of de aansprakelijkheid daarvoor. -/
@[artikel "7:658" 3]
inductive Veiligheidsbeding where
  /-- De werknemer moet zelf doen of betalen wat lid 1 van de werkgever vraagt, zoals veiligheidsschoenen kopen. -/
  | zorgVoorWerknemer
  /-- "U werkt op eigen risico." -/
  | uitsluiting
  /-- Hoogstens dit bedrag. -/
  | maximum (bedrag : Nat)
  /-- De werknemer moet bewijzen dat de werkgever aansprakelijk is. `geslaagd`: dat bewijs lukt hem. -/
  | bewijslastWerknemer (geslaagd : Bool)
  /-- Iets beters dan de wet, zoals een vergoeding zonder uitwegen. -/
  | inVoordeel
  deriving DecidableEq, Repr

/-- Art. 7:658 lid 3: de geldigheid van het beding bij een vordering op deze grond. Over de plicht van lid 1 alleen bij een arbeidsovereenkomst (lezing 8). -/
@[artikel "7:658" 1, artikel "7:658" 3, artikel "7:658" 4]
def Veiligheidsbeding.geldigheid (b : Veiligheidsbeding) (g : Werkgeversgrond) (c : Option Contract) (inBeroepOfBedrijf : Bool) (bron : Afspraakbron) : Geldigheid :=
  (if b == .zorgVoorWerknemer then (if c.any art7_610_arbeidsovereenkomst then .nooitTenNadele else .regelend) else g.dwang c inBeroepOfBedrijf : Arbeidsdwang).beding bron (b != .inVoordeel)

/-- Wat de werkgever met dit beding op deze grond moet betalen. Een vernietigbaar beding werkt tot de werknemer het vernietigt. Wat een gunstiger beding extra geeft, staat hier niet. -/
@[artikel "7:658" 3]
def Werkgeversgrond.metBeding (g : Werkgeversgrond) (c : Option Contract) (inBeroepOfBedrijf : Bool) (schade : Nat) (b : Veiligheidsbeding) (bron : Afspraakbron) (vernietigd : Bool) : Nat :=
  let volgensWet := if g.aansprakelijk c inBeroepOfBedrijf then schade else 0
  if b.geldigheid g c inBeroepOfBedrijf bron == .vernietigbaar && vernietigd then volgensWet else match b with
    | .uitsluiting => 0
    | .maximum n => min n volgensWet
    | .bewijslastWerknemer geslaagd => if geslaagd then volgensWet else 0
    | .zorgVoorWerknemer | .inVoordeel => volgensWet

/-- **"Werken op eigen risico" kan niet, ook niet in een cao, en ook niet voor fouten van een collega.** Het beding is vernietigbaar: na vernietiging moet de werkgever gewoon betalen. De termijn daarvoor begint pas als hij zich erop beroept (art. 7:614). Een zzp'er die in een bedrijf werkt, is net zo beschermd; bij een particulier verbiedt dit lid het beding niet. -/
theorem art7_658_lid3_beding (b : Afspraakbron) : let dienst := some voorbeelddienstverband; let val := Werkgeversgrond.werkschade voorbeeldval; let collega := Werkgeversgrond.foutVanCollega (.zakelijk true true) true; let n (g : Werkgeversgrond) (c : Option Contract) (bedrijf : Bool) := g.metBeding c bedrijf 900 .uitsluiting b true
    n val dienst false = 900 ∧ n collega dienst false = 900 ∧ n (.andereTitel3 true) dienst false = 900 ∧ n val none true = 900 ∧ n collega (some voorbeeldzzp) true = 900 ∧ n collega (some voorbeeldzzp) false = 0 ∧ n (.anders true) dienst false = 0 ∧
    val.metBeding dienst false 900 .uitsluiting b false = 0 ∧ (art7_614_grond (collega.dwang dienst false) b true none).map (·.laatsteDag) = some none := by cases b <;> decide

/-- **Ook half uitsluiten kan niet**: geen maximum en geen omgekeerde bewijslast. Van € 9 schade blijft met een maximum van € 5 maar € 5 over, tot de werknemer het beding vernietigt. Een beding in zijn voordeel is geldig. Was de werkgever toch al niet aansprakelijk, dan levert vernietigen niets op. -/
theorem art7_658_lid3_gedeeltelijk (b : Afspraakbron) : let val := Werkgeversgrond.werkschade voorbeeldval; let c := some voorbeelddienstverband; let n (x : Veiligheidsbeding) (v : Bool) := val.metBeding c false 900 x b v; let g (x : Veiligheidsbeding) := x.geldigheid val c false b
    g (.maximum 500) = .vernietigbaar ∧ n (.maximum 500) false = 500 ∧ n (.maximum 500) true = 900 ∧ g (.bewijslastWerknemer false) = .vernietigbaar ∧ n (.bewijslastWerknemer false) false = 0 ∧ n (.bewijslastWerknemer false) true = 900 ∧ n (.bewijslastWerknemer true) false = 900 ∧ g .inVoordeel = .geldig ∧
    (Werkgeversgrond.andereTitel3 false).metBeding c false 900 .uitsluiting b true = 0 := by cases b <;> decide

/-- **Een werknemer zijn eigen veiligheidsschoenen laten betalen, kan niet worden afgesproken** (lezing 7): dat is de zorg van lid 1. Met een zzp'er mag dat wel (lezing 8), maar bij een ongeluk is het bedrijf toch aansprakelijk. -/
theorem art7_658_lid3_schoenen (b : Afspraakbron) : let val := Werkgeversgrond.werkschade voorbeeldval; let g (c : Contract) := Veiligheidsbeding.zorgVoorWerknemer.geldigheid val (some c) true b
    g voorbeelddienstverband = .vernietigbaar ∧ g voorbeeldzzp = .geldig ∧ val.metBeding (some voorbeeldzzp) true 900 .zorgVoorWerknemer b false = 900 ∧ Veiligheidsbeding.uitsluiting.geldigheid val (some voorbeeldzzp) true b = .vernietigbaar := by cases b <;> decide

/-- **De werkgever kan zelf alles goed hebben gedaan en toch moeten betalen**: volgens art. 6:170 voor de fout van een collega. De kans op die fout moet dan door de opgedragen taak zijn vergroot, en hij moet zeggenschap hebben gehad. Onderling draagt die collega niets, tenzij de schade het gevolg is van zijn opzet of bewuste roekeloosheid (art. 6:170 lid 3). "Uit de omstandigheden van het geval, mede gelet op de aard van hun verhouding, kan anders
voortvloeien": dan geldt het deel dat daaruit volgt, `d`. -/
theorem art7_658_naast6_170 (kans zeggenschap : Bool) (s d : Nat) : let goed := { voorbeeldval with gesteld := voorbeeldval.nodig.map (·, bewezenStelling) }; let c := some voorbeelddienstverband
    (Werkgeversgrond.werkschade goed).aansprakelijk c false = false ∧ (Werkgeversgrond.foutVanCollega (.zakelijk kans zeggenschap) true).aansprakelijk c false = (kans && zeggenschap) ∧ art6_170_lid3_deelOndergeschikte s false s = 0 ∧ art6_170_lid3_deelOndergeschikte s true s = s ∧ art6_170_lid3_deelOndergeschikte s false s (some d) = min s d := by
  refine ⟨by decide, rfl, by simp [art6_170_lid3_deelOndergeschikte], by simp [art6_170_lid3_deelOndergeschikte], rfl⟩

/-- De gedraging van een werkgever die tekortschiet in de zorg van lid 1: "strijd met een wettelijke plicht" (art. 6:162 lid 2). -/
@[artikel "7:658" 1, artikel "6:162" 2]
def art7_658_lid1_gedraging (nodig gedaan : List Veiligheidszorg) : Gedraging := { strijdMetWettelijkePlicht := !art7_658_lid1_nagekomen nodig gedaan }

/-- **Te weinig zorg is ook een onrechtmatige daad, maar lid 2 is makkelijker voor de werknemer.** Kan de werkgever niet bewijzen dat hij de nodige zorg nam, dan is hij op grond van lid 2 aansprakelijk. Wie zich op art. 6:162 beroept, draagt volgens art. 150 Rv zelf de bewijslast: een betwist en onbewezen feit,
zoals het tekort in de zorg, helpt hem niet. -/
theorem art7_658_naast6_162 (nodig gedaan : List Veiligheidszorg) : (art6_162_lid2_onrechtmatig (art7_658_lid1_gedraging nodig gedaan) = true ↔ art7_658_lid1_nagekomen nodig gedaan = false) ∧
    { voorbeeldval with gesteld := voorbeeldval.nodig.map (·, onbewezenStelling) }.aansprakelijk (some voorbeelddienstverband) false = true ∧ art150_wintOpDitPunt onbewezenStelling (art150_bewijslast .eiser) .eiser = false := by
  refine ⟨?_, by decide, by decide⟩
  simp [art6_162_lid2_onrechtmatig, art7_658_lid1_gedraging]

/-! ## De rechter (art. 7:658 lid 4, tweede zin) -/

/-- Art. 7:658 lid 4, tweede zin: maakt dit lid de kantonrechter bevoegd? Alleen voor "vorderingen op grond van de eerste zin", dus van wie geen arbeidsovereenkomst met de gedaagde heeft, en niet voor een vordering op een andere grond. Bij een arbeidsovereenkomst volgt de bevoegdheid uit art. 93 Rv. -/
@[artikel "7:658" 4]
def Werkgeversgrond.kantonrechterVolgensLid4 (g : Werkgeversgrond) (c : Option Contract) (inBeroepOfBedrijf : Bool) : Bool := match g with
  | .werkschade _ => !c.any art7_610_arbeidsovereenkomst && inBeroepOfBedrijf
  | _ => false

vereist WetboekVanBurgerlijkeRechtsvordering art "93" voor Werkgeversgrond.kantonrechterVolgensLid4 omdat "art. 7:658 lid 4: een zaak waarvoor de wet de kantonrechter aanwijst; en zaken over een arbeidsovereenkomst"

/-- **Een uitzendkracht kan de inlener voor de kantonrechter dagen, hoe hoog de schade ook is.** Baseert hij zich alleen op art. 6:162, dan helpt dit lid hem niet, en tegen een particulier ook niet. -/
theorem art7_658_lid4_kantonrechter (s : Nat) (o : OnrechtmatigeDaad) : let w := Werkgeversgrond.werkschade { voorbeeldval with schade := s }
    w.kantonrechterVolgensLid4 none true = true ∧ w.kantonrechterVolgensLid4 (some voorbeeldzzp) true = true ∧ w.kantonrechterVolgensLid4 (some voorbeelddienstverband) true = false ∧ w.kantonrechterVolgensLid4 none false = false ∧
    (Werkgeversgrond.eigenDaad o).kantonrechterVolgensLid4 none true = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
