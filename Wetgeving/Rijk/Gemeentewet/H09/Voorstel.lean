import Wetgeving.Rijk.Gemeentewet.H02.Vergadering
import Wetgeving.Rijk.Gemeentewet.H09.Raad
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H03.OpenbareVoorbereiding
import Wetgeving.Rijk.WetOpDeIdentificatieplicht.H01.Documenten

/-!
# Gemeentewet, hoofdstuk IX: voorstellen, inspraak, prostitutie, overdracht en naam (art. 147a, 147b, 150, 151a, 157 en 158)

Bron: BWBR0005416, toestand 31 januari 2024, geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005416/2024-02-09>
-/

namespace Wetgeving.Gemeentewet

/-! ## Art. 147a en 147b: initiatief en amendement -/

/-- Wat een raadslid kan indienen (art. 147a lid 1 en 147b lid 1). -/
@[artikel "147a" 1, artikel "147b" 1]
inductive Raadsvoorstel where
  | verordening
  /-- Een ander voorstel. -/
  | ander
  /-- Art. 147b: een wijziging van een ontwerp dat op de agenda staat. -/
  | amendement (ontwerpGeagendeerd : Bool)
  deriving DecidableEq, Repr

/-- Art. 147a lid 1 en 147b lid 1: één raadslid is genoeg om iets voor te stellen. -/
@[artikel "147a" 1, artikel "147b" 1]
def Raadsvoorstel.magIndienen (v : Raadsvoorstel) (indieners : Nat) : Bool :=
  decide (1 ≤ indieners) && match v with
    | .amendement g => g
    | _ => true

/-- Art. 147a lid 2 en 3 en 147b lid 2: wat de raad over het voorstel regelt. Alleen aan een ander voorstel dan een verordening of
amendement kan hij voorwaarden stellen, zoals steun van meer leden. -/
@[artikel "147a" 2, artikel "147a" 3, artikel "147b" 2]
def Raadsvoorstel.voorwaardenMogelijk : Raadsvoorstel → Bool
  | .ander => true
  | _ => false

/-- Art. 147a lid 4: de raad besluit pas nadat het college zijn wensen en bedenkingen kon geven. Voor een amendement staat dat er niet:
art. 147b lid 2 verklaart alleen lid 2 van toepassing. -/
@[artikel "147a" 4, artikel "147b" 2]
def Raadsvoorstel.magBesluiten (v : Raadsvoorstel) (collegeGehoord : Bool) : Bool :=
  match v with
  | .amendement _ => true
  | _ => collegeGehoord

/-! ## Art. 150: inspraak -/

/-- De inspraakverordening (art. 150). -/
@[artikel "150" 1, artikel "150" 2]
structure Inspraakregeling where
  /-- Lid 1: de raad moet een verordening hebben. -/
  vastgesteld : Bool
  /-- Lid 2: de verordening regelt voor dit beleid een andere procedure. -/
  andereProcedure : Bool
  deriving DecidableEq, Repr

/-- Art. 150 lid 2: geldt afdeling 3.4 Awb voor de inspraak? Ja, tenzij de verordening anders bepaalt. -/
@[artikel "150" 2]
def Inspraakregeling.afdeling3_4 (i : Inspraakregeling) : Bool := !(i.vastgesteld && i.andereProcedure)

/-- Art. 150: wie mag inspreken. In afdeling 3.4 zijn dat alleen belanghebbenden (art. 3:15 lid 1 Awb), tenzij anderen worden
toegelaten; art. 150 lid 1 noemt ook ingezetenen. -/
@[artikel "150" 1]
def art150_magInspreken (ingezetene belanghebbende : Bool) : Bool := Awb.art3_15_magZienswijze belanghebbende ingezetene

/-- Zonder verordening geldt de standaard van de Awb: stukken ten minste zes weken ter inzage. -/
theorem art150_zesWeken (i : Inspraakregeling) (h : i.vastgesteld = false) :
    i.afdeling3_4 = true ∧ Awb.art3_16_lid1_weken none = 6 := by
  simp [Inspraakregeling.afdeling3_4, h, Awb.art3_16_lid1_weken]

/-! ## Art. 151a: prostitutie -/

/-- Waarover de raad voorschriften kan stellen (art. 151a lid 1 en 3). -/
@[artikel "151a" 1, artikel "151a" 3]
inductive Prostitutievoorschrift where
  /-- Lid 1: "bedrijfsmatig" gelegenheid geven tot seksuele handelingen met een derde tegen betaling, zoals een seksinrichting. -/
  | gelegenheidGeven (bedrijfsmatig tegenBetaling : Bool)
  /-- Lid 3: passanten bewegen tot prostitutie, zoals tippelen of raamprostitutie. -/
  | passantenWerven
  | ander
  deriving DecidableEq, Repr

@[inherit_doc Prostitutievoorschrift, artikel "151a" 1, artikel "151a" 3]
def Prostitutievoorschrift.valtOnder : Prostitutievoorschrift → Bool
  | .gelegenheidGeven b t => b && t
  | .passantenWerven => true
  | .ander => false

/-- Art. 151a lid 2 en 3: de toonplicht bij het toezicht. Hier geldt zij ook onder de veertien jaar, zodat de toezichthouder kan nagaan
hoe oud iemand is. -/
@[artikel "151a" 2, artikel "151a" 3]
def art151a_toonplicht (v : Prostitutievoorschrift) (geboren op : Datum) (vorderingDoorToezichthouder : Bool) : Bool :=
  WetOpDeIdentificatieplicht.art2_toonplicht geboren op vorderingDoorToezichthouder ||
    (v.valtOnder && vorderingDoorToezichthouder)

/-- Art. 151a lid 2: een rijbewijs (art. 1 lid 1 onder 4° Wet op de identificatieplicht) volstaat hier niet. -/
@[artikel "151a" 2]
def art151a_documentVoldoet : WetOpDeIdentificatieplicht.Document → Bool
  | .rijbewijs _ | .ministerieel _ => false
  | d => WetOpDeIdentificatieplicht.art1_identiteitsbewijs d

/-- Een kind van twaalf hoeft zich normaal niet te legitimeren, bij controle van een seksinrichting wel. -/
example : art151a_toonplicht .ander ⟨2011, 5, 1⟩ ⟨2024, 2, 9⟩ true = false ∧
    art151a_toonplicht (.gelegenheidGeven true true) ⟨2011, 5, 1⟩ ⟨2024, 2, 9⟩ true = true := by decide

/-! ## Art. 157 en 167: regels bij overgedragen bevoegdheden -/

/-- Soorten voorschriften over een bevoegdheid. -/
@[artikel "157" 1, artikel "157" 2, artikel "167" 1, artikel "167" 2]
inductive Voorschriftsoort where
  | bevoegdheid | uitoefening | toezicht | vergaderingen
  deriving DecidableEq, Repr

/-- Art. 157 en 167: wat voor raad of college gold, geldt ook na overdracht, behalve de regels over vergaderingen. -/
@[artikel "157" 1, artikel "157" 2, artikel "167" 1, artikel "167" 2]
def Voorschriftsoort.gaatMee (v : Voorschriftsoort) : Bool := v != .vergaderingen

/-! ## Art. 158: de naam van de gemeente -/

/-- Art. 158: het raadsbesluit over de naam: ter kennis van minister en provincie, met een ingangsdatum minstens een jaar later. -/
@[artikel "158" 1, artikel "158" 2, artikel "158" 3]
def art158_geldig (besluit ingang : Datum) (gemeldAanMinisterEnProvincie : Bool) : Bool :=
  gemeldAanMinisterEnProvincie && decide (Kalender.jarenLater besluit.nr 1 ≤ ingang.nr)

example : art158_geldig ⟨2024, 2, 9⟩ ⟨2025, 2, 9⟩ true = true ∧ art158_geldig ⟨2024, 2, 9⟩ ⟨2025, 1, 1⟩ true = false := by
  decide +kernel

end Wetgeving.Gemeentewet
