import Wetgeving.Rijk.Kieswet.HA.Begrippen
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Verblijf
import Wetgeving.Rijk.WetBasisregistratiePersonen.H01.Algemeen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Ontzettingsvonnis

/-!
# Kieswet, hoofdstuk B: het kiesrecht

Bron: BWBR0004627, toestand 1 oktober 2026 (zie `HA/Begrippen.lean`). De verwante regels voor andere
organen staan er meteen bij: art. Pa 2 (kiescollege niet-ingezetenen), Q 1 (Eerste Kamer), Y 3 (Europees
Parlement), Ya 14 (eilandsraad) en Ya 22 (kiescollege in Caribisch Nederland).

Drie peilmomenten lopen door elkaar:

* nationaliteit, woonplaats en uitsluiting: de dag van de **kandidaatstelling**;
* de leeftijd van achttien jaar: de dag van de **stemming**;
* de vrijheidsbeneming van art. B 6: de dag van de stemming.

Het verblijfsrecht komt uit art. 8 Vreemdelingenwet 2000. Waar iemand "werkelijke woonplaats" heeft, is
een feit; art. B 4 geeft een weerlegbaar vermoeden uit de basisregistratie personen. Of iemand is uitgesloten, volgt uit de
strafvonnissen en art. 31 Wetboek van Strafrecht.
-/

namespace Wetgeving.Kieswet

open Wetgeving.Vreemdelingenwet2000 (Grond Verblijf art8_gronden)

/-! ## Werkelijke woonplaats -/

/-- De werkelijke woonplaats, voor zover de wet onderscheid maakt. `G` is het type gebied (gemeente). -/
inductive Woonplaats (G : Type) where
  /-- In een gemeente in het Europese deel van Nederland. -/
  | gemeente (g : G)
  /-- In het openbaar lichaam Bonaire, Sint Eustatius of Saba. -/
  | openbaarLichaam (g : G)
  /-- In Aruba, Curaçao of Sint Maarten. -/
  | arubaCuracaoSintMaarten
  /-- Elders buiten Nederland, in een andere lidstaat van de Europese Unie of daarbuiten. -/
  | elders
  deriving DecidableEq, Repr

/-- Ingezetene van Nederland (art. B 4 lid 1); de openbare lichamen horen bij Nederland. -/
@[artikel "B 4" 1]
def Woonplaats.inNederland {G : Type} : Woonplaats G → Bool
  | .gemeente _ | .openbaarLichaam _ => true
  | _ => false

/-- Art. B 4 lid 2: wie als ingezetene met een adres in een gemeente is ingeschreven, wordt behoudens
tegenbewijs geacht daar te wonen. `tegenbewijs` is de woonplaats die is komen vast te staan. -/
@[artikel "B 4" 2]
def art_B4_lid2_woonplaats {G : Type} (inschrijving : Option (WetBasisregistratiePersonen.Persoonslijststatus × G))
    (tegenbewijs : Option (Woonplaats G)) : Option (Woonplaats G) :=
  match tegenbewijs with
  | some w => some w
  | none => inschrijving.bind fun (p, g) =>
      if WetBasisregistratiePersonen.art1_1_f_ingezetene p then some (.gemeente g) else none

/-- Art. B 4 lid 3: hetzelfde vermoeden voor het waterschap waaronder het adres valt. -/
@[artikel "B 4" 3]
def art_B4_lid3_waterschap {G W : Type} (waterschapVan : G → W)
    (inschrijving : Option (WetBasisregistratiePersonen.Persoonslijststatus × G))
    (tegenbewijs : Option W) : Option W :=
  tegenbewijs.orElse fun _ => inschrijving.bind fun (p, g) =>
    if WetBasisregistratiePersonen.art1_1_f_ingezetene p then some (waterschapVan g) else none

/-- Het vermoeden wijkt voor tegenbewijs. -/
theorem art_B4_lid2_weerlegbaar {G : Type} (i : Option (WetBasisregistratiePersonen.Persoonslijststatus × G))
    (w : Woonplaats G) : art_B4_lid2_woonplaats i (some w) = some w := rfl

/-! ## De persoon -/

/-- Wat over een persoon moet vaststaan om het kiesrecht te bepalen. -/
structure Persoon (G : Type) where
  geboren : Datum
  /-- Nederlander op de dag van de kandidaatstelling. -/
  nederlander : Bool
  /-- Onderdaan van een lidstaat van de Europese Unie (een Nederlander is dat ook). -/
  unieburger : Bool
  /-- Werkelijke woonplaats op de dag van de kandidaatstelling. -/
  woonplaats : Woonplaats G
  /-- Art. B 1 lid 2 onder a: aantal jaren dat iemand ingezetene van Nederland is geweest. -/
  jarenIngezeteneGeweest : Nat := 0
  /-- Art. B 1 lid 2 onder b: in Nederlandse openbare dienst in Aruba, Curaçao of Sint Maarten, of
  Nederlandse partner of kind in de gemeenschappelijke huishouding daarvan. -/
  nederlandseOpenbareDienst : Bool := false
  /-- Verblijf volgens de Vreemdelingenwet 2000. -/
  verblijf : Option Verblijf := none
  /-- Rechtmatig verblijf op grond van een zetelverdrag met een internationale organisatie. -/
  zetelverdrag : Bool := false
  /-- Art. 3 of 6 Wet toelating en uitzetting BES. -/
  verblijfBES : Bool := false
  /-- Art. B 3 lid 2 onder b: volle jaren onafgebroken ingezetene met een verblijfsrecht als bedoeld in
  dat lid, onmiddellijk vóór de dag van de kandidaatstelling. -/
  onafgebrokenJaren : Nat := 0
  /-- Art. B 3 lid 3: door een andere staat uitgezonden lid van een diplomatieke of consulaire
  vertegenwoordiging, of niet-Nederlands gezinslid daarvan. -/
  diplomaat : Bool := false
  /-- De strafvonnissen waarin een ontzetting is uitgesproken. Of iemand van het kiesrecht is uitgesloten, volgt daaruit
  (`Persoon.ontzet`). -/
  ontzettingen : List WetboekVanStrafrecht.Ontzettingsvonnis := []
  /-- Art. Y 3 onder b, 3°: uitgesloten in de lidstaat waarvan de persoon onderdaan is. -/
  uitgeslotenInEigenLidstaat : Bool := false
  deriving DecidableEq, Repr

/-- De twee peildagen van een verkiezing. -/
structure Peildagen where
  kandidaatstelling : Datum
  stemming : Datum
  deriving DecidableEq, Repr

/-- De leeftijdseis: op de dag van de stemming achttien jaar. -/
def Persoon.achttien {G : Type} (p : Persoon G) (d : Peildagen) : Bool :=
  Datum.leeftijdBereikt p.geboren d.stemming 18

/-- Art. B 5 lid 1: "zij die bij onherroepelijke rechterlijke uitspraak van het kiesrecht zijn ontzet", op deze dag. -/
@[artikel "B 5" 1]
def ontzetVanKiesrecht (vonnissen : List WetboekVanStrafrecht.Ontzettingsvonnis) (dag : Datum) : Bool :=
  vonnissen.any fun v => v.ontzetting.recht == .kiesrecht && v.geldtOp dag.nr

@[inherit_doc ontzetVanKiesrecht, artikel "B 5" 1]
def Persoon.ontzet {G : Type} (p : Persoon G) (dag : Datum) : Bool := ontzetVanKiesrecht p.ontzettingen dag

/-! ## Art. B 1 en Pa 2: Nederlanders buiten Nederland -/

/-- Art. B 1 lid 1 en 2 (gelijk aan Pa 2 lid 1 en 2): de Nederlander in Aruba, Curaçao of Sint Maarten
valt buiten het kiesrecht, tenzij hij tien jaren ingezetene is geweest of de openbare dienst hem of zijn
gezin daar brengt. -/
@[artikel "B 1" 2, artikel "Pa 2" 2]
def art_B1_lid2_uitgezonderd {G : Type} (p : Persoon G) : Bool :=
  match p.woonplaats with
  | .arubaCuracaoSintMaarten => !(decide (10 ≤ p.jarenIngezeteneGeweest) || p.nederlandseOpenbareDienst)
  | _ => false

/-- Art. B 1: kiesrecht voor de Tweede Kamer. -/
@[artikel "B 1"]
def art_B1_kiesgerechtigd {G : Type} (p : Persoon G) (d : Peildagen) : Bool :=
  p.nederlander && p.achttien d && !art_B1_lid2_uitgezonderd p && !p.ontzet d.kandidaatstelling

/-- Art. Pa 2: kiesrecht voor het kiescollege voor Nederlanders die geen ingezetenen zijn. -/
@[artikel "Pa 2"]
def art_Pa2_kiesgerechtigd {G : Type} (p : Persoon G) (d : Peildagen) : Bool :=
  p.nederlander && p.achttien d && !p.woonplaats.inNederland && !art_B1_lid2_uitgezonderd p && !p.ontzet d.kandidaatstelling

/-! ## Art. B 2–B 3: provincie, waterschap en gemeente -/

/-- Woont de persoon in een gemeente die bij het gebied van het orgaan hoort? -/
def Persoon.woontIn {G : Type} (p : Persoon G) (gebied : G → Bool) : Bool :=
  match p.woonplaats with
  | .gemeente g => gebied g
  | _ => false

/-- Art. B 2: ingezetene van de provincie, Nederlander en achttien. -/
@[artikel "B 2"]
def art_B2_kiesgerechtigd {G : Type} (provincie : G → Bool) (p : Persoon G) (d : Peildagen) : Bool :=
  p.woontIn provincie && p.nederlander && p.achttien d && !p.ontzet d.kandidaatstelling

/-- Art. B 3 lid 2 onder a: de gronden van art. 8 Vreemdelingenwet 2000 die meetellen. -/
@[artikel "B 3" 2]
def art_B3_lid2_gronden : List Grond := [.a, .b, .c, .d, .e, .l]

/-- Rechtmatig verblijf op een van de genoemde gronden van art. 8 Vreemdelingenwet 2000. -/
def Persoon.verblijfVw {G : Type} (p : Persoon G) (dag : Dag) : Bool :=
  p.verblijf.any fun v => (art8_gronden v dag).any (art_B3_lid2_gronden.contains ·)

/-- Art. B 3 lid 2 onder a: rechtmatig verblijf op de dag van de kandidaatstelling. -/
@[artikel "B 3" 2]
def art_B3_lid2_a_verblijf {G : Type} (p : Persoon G) (d : Peildagen) : Bool :=
  p.verblijfVw d.kandidaatstelling.nr || p.zetelverdrag

/-- Art. B 3 lid 2: wie geen onderdaan van een lidstaat is, heeft rechtmatig verblijf nodig en was vijf
jaren onafgebroken ingezetene met verblijfsrecht. -/
@[artikel "B 3" 2]
def art_B3_lid2_voldaan {G : Type} (p : Persoon G) (d : Peildagen) : Bool :=
  p.unieburger || (art_B3_lid2_a_verblijf p d && decide (5 ≤ p.onafgebrokenJaren))

/-- Art. B 3 lid 3: uitgezonden diplomaten en hun niet-Nederlandse gezinsleden. -/
@[artikel "B 3" 3]
def art_B3_lid3_uitgezonderd {G : Type} (p : Persoon G) : Bool := !p.nederlander && p.diplomaat

/-- Art. B 3: kiesrecht voor de gemeenteraad. -/
@[artikel "B 3"]
def art_B3_kiesgerechtigd {G : Type} (gemeente : G → Bool) (p : Persoon G) (d : Peildagen) : Bool :=
  p.woontIn gemeente && p.achttien d && (p.nederlander || art_B3_lid2_voldaan p d) &&
    !art_B3_lid3_uitgezonderd p && !p.ontzet d.kandidaatstelling

/-- Art. B 2a lid 2: van art. B 3 geldt lid 2 alleen "aanhef en onderdeel a", en lid 3. -/
@[artikel "B 2a"]
def art_B2a_kiesgerechtigd {G : Type} (waterschap : G → Bool) (p : Persoon G) (d : Peildagen) : Bool :=
  p.woontIn waterschap && p.achttien d &&
    (p.nederlander || p.unieburger || art_B3_lid2_a_verblijf p d) &&
    !art_B3_lid3_uitgezonderd p && !p.ontzet d.kandidaatstelling

/-- Wie voor de raad mag stemmen, mag dat ook voor het waterschap in hetzelfde gebied. -/
theorem art_B2a_ruimerDanB3 {G : Type} (gebied : G → Bool) (p : Persoon G) (d : Peildagen)
    (h : art_B3_kiesgerechtigd gebied p d = true) : art_B2a_kiesgerechtigd gebied p d = true := by
  simp only [art_B3_kiesgerechtigd, art_B2a_kiesgerechtigd, art_B3_lid2_voldaan, Bool.and_eq_true,
    Bool.or_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨⟨⟨⟨h1, h2⟩, ?_⟩, h4⟩, h5⟩
  rcases h3 with h3 | h3 | h3
  · exact .inl (.inl h3)
  · exact .inl (.inr h3)
  · exact .inr h3.1

/-! ## Art. Ya 14: de eilandsraad, en Q 1, Ua 1 en Ya 30: de Eerste Kamer -/

/-- Woont de persoon in dit openbaar lichaam? -/
def Persoon.woontInLichaam {G : Type} (p : Persoon G) (lichaam : G → Bool) : Bool :=
  match p.woonplaats with
  | .openbaarLichaam g => lichaam g
  | _ => false

/-- Art. Ya 14: kiesrecht voor de eilandsraad. Anders dan bij de gemeenteraad geldt de eis van verblijf
en vijf jaren voor ieder die geen Nederlander is, ook voor onderdanen van andere lidstaten. -/
@[artikel "Ya 14"]
def art_Ya14_kiesgerechtigd {G : Type} (lichaam : G → Bool) (p : Persoon G) (d : Peildagen) : Bool :=
  p.woontInLichaam lichaam && p.achttien d &&
    (p.nederlander || ((p.verblijfBES || p.zetelverdrag) && decide (5 ≤ p.onafgebrokenJaren))) &&
    !art_B3_lid3_uitgezonderd p && !p.ontzet d.kandidaatstelling

/-- Art. Ya 22 met B 2: kiesrecht voor het kiescollege in een openbaar lichaam. De regels voor provinciale staten gelden, met "het openbaar
lichaam" in plaats van "de provincie". Alleen Nederlanders kiezen dus mee. -/
@[artikel "Ya 22", artikel "B 2"]
def art_Ya22_kiesgerechtigd {G : Type} (lichaam : G → Bool) (p : Persoon G) (d : Peildagen) : Bool :=
  p.woontInLichaam lichaam && p.nederlander && p.achttien d && !p.ontzet d.kandidaatstelling

/-- **Wie voor het kiescollege kiest, kiest ook voor de eilandsraad; omgekeerd niet.** Een inwoner zonder de Nederlandse nationaliteit mag
de eilandsraad kiezen, maar niet het college dat de Eerste Kamer kiest. -/
theorem art_Ya22_engerDanYa14 {G : Type} (lichaam : G → Bool) (p : Persoon G) (d : Peildagen) :
    art_Ya22_kiesgerechtigd lichaam p d = (p.nederlander && art_Ya14_kiesgerechtigd lichaam p d) := by
  cases hn : p.nederlander <;> simp [art_Ya22_kiesgerechtigd, art_Ya14_kiesgerechtigd, art_B3_lid3_uitgezonderd, hn]

/-- Art. Q 1 lid 1, Ua 1 lid 1 en Ya 30 lid 1: de kiezers van de Eerste Kamer. -/
@[artikel "Q 1" 1, artikel "Ua 1" 1, artikel "Ya 30" 1]
inductive KiezerEersteKamer where
  | lidProvincialeStaten
  | lidKiescollegeNietIngezetenen
  | lidKiescollegeCaribisch
  deriving DecidableEq, Repr

/-! ## Art. Y 3: het Europees Parlement -/

/-- Art. Y 3: Nederlanders, waar zij ook wonen, en onderdanen van andere lidstaten die in het Europese
deel van Nederland wonen. -/
@[artikel "Y 3"]
def art_Y3_kiesgerechtigd {G : Type} (p : Persoon G) (d : Peildagen) : Bool :=
  if p.nederlander then p.achttien d && !p.ontzet d.kandidaatstelling
  else p.unieburger && p.woontIn (fun _ => true) && p.achttien d && !p.ontzet d.kandidaatstelling &&
    !p.uitgeslotenInEigenLidstaat

/-- Nederlanders in Aruba, Curaçao en Sint Maarten kiezen altijd mee voor het Europees Parlement, ook als
art. B 1 hen van de Tweede Kamer uitsluit. -/
theorem art_Y3_ruimerDanB1 {G : Type} (p : Persoon G) (d : Peildagen)
    (h : art_B1_kiesgerechtigd p d = true) : art_Y3_kiesgerechtigd p d = true := by
  simp only [art_B1_kiesgerechtigd, Bool.and_eq_true] at h
  simp [art_Y3_kiesgerechtigd, h.1.1.1, h.1.1.2, h.2]

/-! ## Art. B 5 en B 6: uitsluiting en vrijheidsbeneming -/

/-- Art. B 5 lid 2: de burgemeester aan wie de minister een ontzetting meldt. -/
@[artikel "B 5" 2]
inductive OntvangerOntzetting (G : Type) where
  | burgemeesterVan (g : G)
  | burgemeesterDenHaag
  deriving DecidableEq, Repr

/-- Art. B 5 lid 2: naar de gemeente van inschrijving, en anders naar 's-Gravenhage. -/
@[artikel "B 5" 2]
def art_B5_lid2_melding {G : Type} : Option G → OntvangerOntzetting G
  | some g => .burgemeesterVan g
  | none => .burgemeesterDenHaag

/-- Wie op de dag van de kandidaatstelling ontzet is, heeft voor geen enkel orgaan kiesrecht. -/
theorem art_B5_uitgesloten {G : Type} (gebied : G → Bool) (p : Persoon G) (d : Peildagen)
    (h : p.ontzet d.kandidaatstelling = true) :
    art_B1_kiesgerechtigd p d = false ∧ art_B2_kiesgerechtigd gebied p d = false ∧
    art_B2a_kiesgerechtigd gebied p d = false ∧ art_B3_kiesgerechtigd gebied p d = false ∧
    art_Pa2_kiesgerechtigd p d = false ∧ art_Y3_kiesgerechtigd p d = false ∧
    art_Ya14_kiesgerechtigd gebied p d = false ∧ art_Ya22_kiesgerechtigd gebied p d = false := by
  simp [art_B1_kiesgerechtigd, art_B2_kiesgerechtigd, art_B2a_kiesgerechtigd, art_B3_kiesgerechtigd,
    art_Pa2_kiesgerechtigd, art_Y3_kiesgerechtigd, art_Ya14_kiesgerechtigd, art_Ya22_kiesgerechtigd, h]

/-- Art. B 6 lid 1 en 2: wie op de dag van de stemming rechtmatig van zijn vrijheid is beroofd, stemt
alleen bij volmacht, tenzij hij feitelijk kan komen of aanspraak heeft op periodiek verlof. -/
@[artikel "B 6"]
def art_B6_alleenBijVolmacht (vrijheidOntnomen voldoendeBewegingsvrijheid
    aanspraakPeriodiekVerlof : Bool) : Bool :=
  vrijheidOntnomen && !voldoendeBewegingsvrijheid && !aanspraakPeriodiekVerlof

/-! ## Voorbeelden -/

/-- De gemeenteraadsverkiezing van 16 maart 2022. -/
def peildagen2022 : Peildagen := ⟨⟨2022, 1, 31⟩, ⟨2022, 3, 16⟩⟩

/-- Een Nederlander die op de dag van de stemming achttien wordt. -/
def voorbeeldJarig : Persoon Nat :=
  { geboren := ⟨2004, 3, 16⟩, nederlander := true, unieburger := true, woonplaats := .gemeente 1 }

-- Jarig op de dag van de stemming: kiesgerechtigd. Een dag later geboren: niet.
example : art_B3_kiesgerechtigd (· == 1) voorbeeldJarig peildagen2022 = true ∧
    art_B3_kiesgerechtigd (· == 1) { voorbeeldJarig with geboren := ⟨2004, 3, 17⟩ } peildagen2022 = false := by
  decide
-- Een onderdaan van een andere lidstaat stemt voor de raad, niet voor provinciale staten.
example : let p := { voorbeeldJarig with nederlander := false }
    art_B3_kiesgerechtigd (· == 1) p peildagen2022 = true ∧
    art_B2_kiesgerechtigd (· == 1) p peildagen2022 = false := by decide
-- Een vluchteling met een asielvergunning en drie jaren verblijf: wel het waterschap, niet de raad.
example : let p := { voorbeeldJarig with
      nederlander := false, unieburger := false, onafgebrokenJaren := 3,
      verblijf := some { status := .andere, vergunningen := [⟨.asiel, 0, none⟩] } }
    art_B2a_kiesgerechtigd (· == 1) p peildagen2022 = true ∧
    art_B3_kiesgerechtigd (· == 1) p peildagen2022 = false := by decide

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- **Tien jaar Nederland is genoeg, negen niet.** Een Nederlander op Curaçao kiest de Tweede Kamer en het kiescollege mee na tien jaar als ingezetene, of door de openbare dienst.
Wie elders in het buitenland woont, heeft daar niets voor nodig. -/
theorem art_B1_tienJaar (n : Nat) (o : Bool) : let p : Persoon Nat := { voorbeeldJarig with woonplaats := .arubaCuracaoSintMaarten, jarenIngezeteneGeweest := n, nederlandseOpenbareDienst := o }
    (art_B1_kiesgerechtigd p peildagen2022 = true ↔ 10 ≤ n ∨ o = true) ∧ art_Pa2_kiesgerechtigd p peildagen2022 = art_B1_kiesgerechtigd p peildagen2022 ∧
      art_Pa2_kiesgerechtigd ({ voorbeeldJarig with woonplaats := .elders } : Persoon Nat) peildagen2022 = true ∧ art_Pa2_kiesgerechtigd voorbeeldJarig peildagen2022 = false := by
  intro p
  have ha : p.achttien peildagen2022 = true := by
    show voorbeeldJarig.achttien peildagen2022 = true
    decide
  have ho : p.ontzet peildagen2022.kandidaatstelling = false := rfl
  have h : art_B1_kiesgerechtigd p peildagen2022 = (decide (10 ≤ n) || o) := by
    simp only [art_B1_kiesgerechtigd, ha, ho]; simp [p, voorbeeldJarig, art_B1_lid2_uitgezonderd]
  refine ⟨by rw [h]; simp, ?_, by decide, by decide⟩
  rw [h]; simp only [art_Pa2_kiesgerechtigd, ha, ho]; simp [p, voorbeeldJarig, art_B1_lid2_uitgezonderd, Woonplaats.inNederland]

/-- **Een gevangene met recht op verlof stemt zelf.** Alleen wie vastzit, niet weg kan en geen verlof heeft, moet iemand machtigen. -/
theorem art_B6_elkeEis (v b p : Bool) : art_B6_alleenBijVolmacht v b p = true ↔ v = true ∧ b = false ∧ p = false := by cases v <;> cases b <;> cases p <;> decide

/-- **Wie in zijn eigen land niet mag stemmen, mag het hier voor Europa ook niet.** Voor een Nederlander telt een uitsluiting elders niet. -/
theorem art_Y3_uitgeslotenElders (u : Bool) : let p : Persoon Nat := { voorbeeldJarig with uitgeslotenInEigenLidstaat := u }
    art_Y3_kiesgerechtigd { p with nederlander := false } peildagen2022 = !u ∧ art_Y3_kiesgerechtigd p peildagen2022 = true := by cases u <;> decide

/-- **Op Bonaire helpt een paspoort van de Europese Unie niet.** Wie geen Nederlander is, heeft verblijfsrecht én vijf jaar nodig; werken voor een internationale organisatie met een zetelverdrag
telt als verblijfsrecht. -/
theorem art_Ya14_elkeEis (b z : Bool) : let p := fun n => ({ voorbeeldJarig with nederlander := false, woonplaats := .openbaarLichaam 1, verblijfBES := b, zetelverdrag := z, onafgebrokenJaren := n } : Persoon Nat)
    art_Ya14_kiesgerechtigd (· == 1) (p 5) peildagen2022 = (b || z) ∧ art_Ya14_kiesgerechtigd (· == 1) (p 4) peildagen2022 = false := by cases b <;> cases z <;> decide

/-- **Eén adres beslist over gemeente én waterschap.** Zonder tegenbewijs volgt het waterschap van art. B 4 lid 3 uit de gemeente van lid 2. -/
theorem art_B4_zelfdeAdres {G W : Type} (f : G → W) (i : Option (WetBasisregistratiePersonen.Persoonslijststatus × G)) :
    art_B4_lid3_waterschap f i none = (art_B4_lid2_woonplaats i none).bind fun | .gemeente g => some (f g) | _ => none := by
  rcases i with _ | ⟨p, g⟩
  · rfl
  · simp only [art_B4_lid3_waterschap, art_B4_lid2_woonplaats, Option.orElse, Option.bind_some]
    split <;> rfl

end Wetgeving.Kieswet
