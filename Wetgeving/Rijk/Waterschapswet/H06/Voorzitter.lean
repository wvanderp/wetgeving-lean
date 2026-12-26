import Wetgeving.Rijk.Gemeentewet.H04.Burgemeester
import Wetgeving.Rijk.Waterschapswet.H05.DagelijksBestuur

/-!
# Waterschapswet, hoofdstuk VI: de voorzitter (art. 46, 47, 49, 51 en 51a)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>

De onverenigbare betrekkingen en verboden handelingen (art. 47 lid 1 en 3) en de eed (50) staan in `H04/Vereisten.lean`, de nevenfuncties en verrekening (48 en 49 lid 3) in `H05/DagelijksBestuur.lean`.
-/

namespace Wetgeving.Waterschapswet

/-- Art. 46 lid 1 en 2: de eerste dag waarop een (her)benoeming voor zes jaar niet meer geldt. -/
@[artikel "46" 1, artikel "46" 2]
def art46_termijnEindigt (ingang : Dag) : Dag := Kalender.jarenLater ingang 6

/-- Wat met de voorzitter bij koninklijk besluit gebeurt (art. 46 lid 1). -/
@[artikel "46" 1]
inductive Voorzittershandeling where
  | benoemen | herbenoemen | schorsen | ontslaan
  deriving DecidableEq, Repr

/-- De weg naar de benoeming (art. 46 lid 3–5). -/
@[artikel "46" 3, artikel "46" 4, artikel "46" 5]
structure Voorzittersvoordracht where
  /-- Lid 3: het algemeen bestuur maakte een aanbeveling met overwegingen over de geschiktheid. -/
  aanbevelingMetOverwegingen : Bool
  /-- Lid 3: er is gestemd, en de stemming was geheim. -/
  gestemd : Bool
  geheim : Bool
  /-- Lid 3: via gedeputeerde staten, met hun beschouwingen. -/
  viaGedeputeerdeStaten : Bool
  /-- De persoon staat op de aanbeveling. -/
  opAanbeveling : Bool
  /-- Lid 5: het algemeen bestuur en gedeputeerde staten zijn over een ander gehoord. -/
  bestuurEnGSGehoord : Bool
  deriving DecidableEq, Repr

/-- Art. 46 lid 1 en 3–5: mag de voordracht voor deze persoon worden gedaan? -/
@[artikel "46" 1, artikel "46" 3, artikel "46" 5]
def Voorzittersvoordracht.inOrde (v : Voorzittersvoordracht) : Bool :=
  v.aanbevelingMetOverwegingen && (v.geheim || !v.gestemd) && v.viaGedeputeerdeStaten && (v.opAanbeveling || v.bestuurEnGSGehoord)

/-- Art. 46 lid 4: vraagt de minister een nieuwe aanbeveling? Als hij de aanbevolenen ongeschikt vindt. -/
@[artikel "46" 4]
def art46_lid4_nieuweAanbeveling (geschiktVolgensMinister : List Bool) : Bool := geschiktVolgensMinister.all (!·)

/-- **De minister kan een ander tot voorzitter voordragen dan het waterschap wil, als hij maar luistert**: horen is genoeg, een zwaarwegende reden hoeft hij niet te geven. Bij een burgemeester moet dat wel. -/
theorem voordracht_andereKandidaat (a s g v h m : Bool) : (Voorzittersvoordracht.mk a s g v false h).inOrde = (a && (g || !s) && v && h) ∧ (Voorzittersvoordracht.mk a s g v true h).inOrde = (a && (g || !s) && v) ∧
    Gemeentewet.ministerMagAfwijken true false false m = false ∧ art46_lid4_nieuweAanbeveling [false, false] = true ∧ art46_lid4_nieuweAanbeveling [false, true] = false := by
  cases a <;> cases s <;> cases g <;> cases v <;> cases h <;> cases m <;> decide

/-- Art. 46 lid 1 en 3: is een aanbeveling van het algemeen bestuur nodig? Alleen "voor de benoeming". -/
@[artikel "46" 1, artikel "46" 3]
def Voorzittershandeling.aanbevelingNodig : Voorzittershandeling → Bool
  | .benoemen => true
  | .herbenoemen | .schorsen | .ontslaan => false

/-- **Voor herbenoeming, schorsing en ontslag geeft de wet het algemeen bestuur geen stem**; de regels staan in een algemene maatregel van bestuur (art. 49). -/
theorem voorzittershandeling_aanbeveling (h : Voorzittershandeling) (d : Dag) : (h.aanbevelingNodig = true ↔ h = .benoemen) ∧ art46_termijnEindigt (Datum.nr ⟨2026, 3, 1⟩) = Datum.nr ⟨2032, 3, 1⟩ ∧ art46_termijnEindigt d = Kalender.jarenLater d 6 := by
  refine ⟨by cases h <;> decide, by decide +kernel, rfl⟩

/-- Art. 46 lid 6: welke fiscale gegevens de minister krijgt: boeten en strafbeschikkingen, opgelegd of nog op te leggen als de termijn niet voorbij was geweest. -/
@[artikel "46" 6]
def art46_lid6_verstrekken (boeteOfStrafbeschikking opgelegd hadGekundMaarTermijnVerstreken : Bool) : Bool := boeteOfStrafbeschikking && (opgelegd || hadGekundMaarTermijnVerstreken)

/-- Art. 47 lid 2: alleen een Nederlander kan voorzitter worden. -/
@[artikel "47" 2]
def art47_benoembaar (nederlander : Bool) : Bool := nederlander

/-- Art. 51: het ambt ontheft van wettelijke verplichtingen tot persoonlijke diensten. -/
@[artikel "51"]
def art51_moetDienstVerrichten (wettelijkePersoonlijkeDienst isVoorzitter : Bool) : Bool := wettelijkePersoonlijkeDienst && !isVoorzitter

/-- **Een Duitser kan in het algemeen bestuur zitten, maar geen voorzitter worden.** Waar de voorzitter woont, regelt de wet niet. -/
theorem art47_nietNederlander (b o v n w i : Bool) : let p : Kieswet.Persoon Nat := { geboren := ⟨1980, 1, 1⟩, nederlander := false, unieburger := true, woonplaats := .gemeente 1 }
    art31_vereisten .ingezetenen p (· == 1) ⟨2026, 12, 1⟩ = true ∧ art47_benoembaar p.nederlander = false ∧ art47_benoembaar n = n ∧ art46_lid6_verstrekken b o v = (b && (o || v)) ∧ art51_moetDienstVerrichten w i = (w && !i) :=
  ⟨by decide +kernel, rfl, rfl, rfl, rfl⟩

/-- Art. 49 lid 1 en 2: de onderwerpen van de rechtspositie die bij of krachtens AMvB worden geregeld, voor zover de wet dat niet deed; ook ten laste van het waterschap. Arbeidsbescherming, geschiktheid en georganiseerd overleg noemt het artikel niet. -/
@[artikel "49" 1, artikel "49" 2]
def art49_amvbNodig (o : Gemeentewet.Art73_Onderwerp) (inWetGeregeld : Bool) : Bool := [Gemeentewet.Art73_Onderwerp.benoemingSchorsingOntslag, .ziekte, .overig].contains o && !inWetGeregeld

/-- De rechtspositie van een burgemeester omvat meer genoemde onderwerpen. -/
theorem art49_naastGemeentewet (o : Gemeentewet.Art73_Onderwerp) (w : Bool) : (art49_amvbNodig o w = true → o.amvbNodig w = true) ∧ art49_amvbNodig .georganiseerdOverleg w = false ∧ art49_amvbNodig .ziekte w = !w ∧
    art49_amvbNodig .benoemingSchorsingOntslag w = !w ∧ art49_amvbNodig .overig w = !w ∧ art49_amvbNodig .geschiktheid w = false := by cases o <;> cases w <;> decide

/-! ## Art. 51a: waarneming -/

/-- Een lid dat kan waarnemen, met zijn geboortedag. -/
@[artikel "51a" 2, artikel "51a" 3]
structure Waarneemlid (P : Type) where
  persoon : P
  geboren : Dag
  deriving DecidableEq, Repr

/-- "Het oudste lid in jaren". -/
@[artikel "51a" 2, artikel "51a" 3]
def oudste {P : Type} : List (Waarneemlid P) → Option (Waarneemlid P)
  | [] => none
  | a :: l => match oudste l with
    | none => some a
    | some b => some (if a.geboren ≤ b.geboren then a else b)

/-- De feiten bij verhindering of ontstentenis van de voorzitter. Verhinderden staan er niet in. -/
@[artikel "51a" 1, artikel "51a" 2, artikel "51a" 3]
structure Waarneming (P : Type) where
  /-- Lid 1: de plaatsvervangend voorzitter, als het reglement in zijn aanwijzing voorziet. -/
  plaatsvervanger : Option P := none
  /-- Lid 1 en 3: het (afgetreden) lid dat het dagelijks bestuur aanwijst; `none`: allen zijn verhinderd. -/
  aangewezen : Option P := none
  /-- Lid 2: het lid dat het algemeen bestuur met de waarneming belast. -/
  doorAlgemeenBestuur : Option P := none
  leden : List (Waarneemlid P)
  deriving DecidableEq, Repr

/-- Art. 51a: wie waarneemt. `wisseldag`: de dag waarop het zittende algemeen bestuur is afgetreden (lid 3); dan komen alleen afgetreden leden in aanmerking, en staat er niets over de plaatsvervanger of een keuze door het algemeen bestuur. -/
@[artikel "51a" 1, artikel "51a" 2, artikel "51a" 3]
def Waarneming.waarnemer {P : Type} (w : Waarneming P) (wisseldag : Bool) : Option P :=
  let oud := (oudste w.leden).map (·.persoon)
  if wisseldag then w.aangewezen.or oud else w.plaatsvervanger.or (w.aangewezen.or (w.doorAlgemeenBestuur.or oud))

/-- De volgorde: plaatsvervanger, aangewezen dagelijks bestuurder, keuze van het algemeen bestuur, oudste lid. In de Gemeentewet gaat het langstzittende raadslid voor, hier het oudste. -/
theorem waarneming_volgorde : let l : List (Waarneemlid String) := [⟨"jong", 900⟩, ⟨"oud", 100⟩, ⟨"midden", 500⟩]
    (Waarneming.mk (some "P") (some "D") (some "A") l).waarnemer false = some "P" ∧ (Waarneming.mk none (some "D") (some "A") l).waarnemer false = some "D" ∧ (Waarneming.mk none none (some "A") l).waarnemer false = some "A" ∧
    (Waarneming.mk none none none l).waarnemer false = some "oud" ∧ (Waarneming.mk (some "P") none (some "A") l).waarnemer true = some "oud" ∧ (Waarneming.mk (some "P") (some "D") none l).waarnemer true = some "D" := by decide

end Wetgeving.Waterschapswet
