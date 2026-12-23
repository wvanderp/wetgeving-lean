import Wetgeving.Rijk.BesluitBestuurlijkeBoeteOverlast.H01.Bijlage

/-!
# Besluit bestuurlijke boete overlast in de openbare ruimte, art. 2–4

Bron: BWBR0024941, toestand 1 januari 2024 (`BWBR0024941_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0024941/2024-02-09>

Het besluit vult art. 154b lid 1 en 6 Gemeentewet in.
-/

namespace Wetgeving.BesluitBestuurlijkeBoeteOverlast

/-- Art. 2: onderwerpen waarvoor geen bestuurlijke boete kan worden opgelegd (onder a–k). -/
@[artikel "2"]
inductive Art2_Uitgezonderd where
  | samenscholingen          -- a
  | betogingen               -- b
  | vechtenOpStraat          -- c
  | inbrekerswerktuigen      -- d
  | steekwapens              -- e
  | seksbedrijf              -- f
  | bedelen                  -- g
  | heling                   -- h
  | hinderlijkDrankgebruik   -- i
  /-- j: het gebruik van verdovende middelen; `cannabis` is van de uitzondering uitgesloten. -/
  | verdovendeMiddelen (cannabis : Bool)
  | drugshandel              -- k
  deriving DecidableEq, Repr

/-- Art. 2: het voorschrift is van de bestuurlijke boete uitgezonderd. `none`: het heeft op geen van de
onderwerpen betrekking. -/
@[artikel "2"]
def art2_uitgezonderd : Option Art2_Uitgezonderd → Bool
  | none => false
  | some (.verdovendeMiddelen cannabis) => !cannabis
  | some _ => true

/-- Art. 3: afvalvoorschriften waarvoor wel een boete kan worden opgelegd (onder a–k). -/
@[artikel "3"]
inductive Art3_Afvalvoorschrift where
  | huishoudelijkInzamelen       -- a
  | huishoudelijkAanbieden       -- b
  | bedrijfsafvalAanbieden       -- c
  | bodemBelasten                -- d
  | straatafval                  -- e
  | doorzoekenOfVerspreiden      -- f
  | afvalbakkenBijHoreca         -- g
  | reclameOpruimen              -- h
  | zwerfafvalBijVervoer         -- i
  | zichtbaarAanwezig            -- j
  | autowrak                     -- k
  deriving DecidableEq, Repr

/-- Bijlage C: het nummer waaronder een onderwerp van art. 3 staat, als het er staat. -/
@[artikel "3", artikel "4" 1]
def Art3_Afvalvoorschrift.nummer : Art3_Afvalvoorschrift → Option Nummer
  | .huishoudelijkInzamelen => some (.c 1)
  | .huishoudelijkAanbieden => some (.c 2)
  | .bedrijfsafvalAanbieden => some (.c 3)
  | .bodemBelasten => some (.c 4)
  | .straatafval => some (.c 5)
  | .doorzoekenOfVerspreiden => some (.c 6)
  | .zwerfafvalBijVervoer => some (.c 7)
  | .zichtbaarAanwezig => some (.c 8)
  | .afvalbakkenBijHoreca | .reclameOpruimen | .autowrak => none

/-- Art. 4: het vaste bedrag, voor natuurlijke personen (lid 2). `none`: het besluit bepaalt de hoogte
niet. -/
@[artikel "4"]
def art4_bedrag (n : Nummer) (rechtspersoon : Bool) : Option Nat :=
  if rechtspersoon then none else (bijlage.find? (·.nummer == n)).map (·.boete)

/-- Voor een rechtspersoon bepaalt het besluit nooit een bedrag. -/
theorem art4_lid2_nietVoorRechtspersoon (n : Nummer) : art4_bedrag n true = none := rfl

/-- Elk nummer van bijlage C dat bij art. 3 hoort, heeft een bedrag. Voor afvalbakken bij de horeca,
reclamemateriaal en autowrakken staat er geen bedrag, zodat de raad het vaststelt (art. 154b lid 6
Gemeentewet). -/
theorem art3_bedragBekend (v : Art3_Afvalvoorschrift) :
    (v.nummer.bind (art4_bedrag · false)).isSome =
      !([.afvalbakkenBijHoreca, .reclameOpruimen, .autowrak] : List Art3_Afvalvoorschrift).contains v := by
  cases v <;> decide +kernel

/-- Het hoogste bedrag van de bijlage is € 420. -/
theorem bijlage_hoogstens420 : bijlage.all (fun r => decide (r.boete ≤ 420)) = true := by
  decide +kernel

/-- Wildplassen: € 150. Fietsen in een park: € 60. -/
example : art4_bedrag (.a 29 0) false = some 150 ∧ art4_bedrag (.a 35 4) false = some 60 := by
  decide +kernel

end Wetgeving.BesluitBestuurlijkeBoeteOverlast
