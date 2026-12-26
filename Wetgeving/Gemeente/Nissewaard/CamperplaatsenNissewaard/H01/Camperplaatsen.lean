import Basis.Verwijzing
import Basis.Looptijd
import Wetgeving.Rijk.RegelingVoertuigen.H01.Kampeerwagen

/-!
# Aanwijzingsbesluit camperplaatsen Nissewaard (CVDR750300/1)

Besluit van het college van 11 november 2025 op grond van APV 4:19 (Gemeenteblad 2025, 549150, 18 december 2025). Art. 1–6.
-/

namespace Wetgeving.CamperplaatsenNissewaard

/-- Art. 3 lid 1: de twee aangewezen locaties, met de tekeningen van bijlage 1 en 2. -/
@[artikel "3" 1]
inductive Locatie where
  | hongerlandsedijk | stompaardsedijk
  deriving DecidableEq, Repr

/-- Art. 3 lid 1: "nabij het adres". -/
@[artikel "3" 1]
def Locatie.adres : Locatie → String
  | .hongerlandsedijk => "Hongerlandsedijk 1 te Spijkenisse"
  | .stompaardsedijk => "Stompaardsedijk 2 te Simonshaven"

def Locatie.alle : List Locatie := [.hongerlandsedijk, .stompaardsedijk]

/-- Art. 2: het aantal plaatsen per locatie. -/
@[artikel "2"]
def Locatie.plaatsen : Locatie → Nat
  | .hongerlandsedijk => 8
  | .stompaardsedijk => 4

/-- Er is in Nissewaard plaats voor twaalf campers tegelijk, op twee verschillende adressen. -/
theorem art2_twaalfPlaatsen : (Locatie.alle.map (·.plaatsen)).sum = 12 ∧ (Locatie.alle.map (·.adres)).Nodup := by decide

/-- Art. 5: in werking op de dag na uitgifte van het gemeenteblad van 18 december 2025. Er is geen einddatum. -/
@[artikel "5"]
def art5_looptijd : Looptijd := ⟨⟨2025, 12, 19⟩, none⟩

/-- Het voertuig, volgens het kentekenbewijs. -/
structure Voertuig where
  motorvoertuig : Bool := true
  categorieM1 : Bool := true
  kenmerken : RegelingVoertuigen.Kampeerkenmerken
  deriving DecidableEq, Repr

/-- Art. 1: een camper is "een motorvoertuig in de voertuigcategorie M1 SA, volgens het bij dit voertuig behorend kentekenbewijs". -/
@[artikel "1"]
def art1_camper (v : Voertuig) : Bool := v.motorvoertuig && v.categorieM1 && v.kenmerken.categorieMSubcategorieSA

/-- Elke camper van dit besluit is een kampeerwagen in de zin van de Regeling voertuigen. Andersom niet: een zelf omgebouwde bus met bed,
tafel, stoelen, keuken en kasten is wel een kampeerwagen, maar zonder SA op het kentekenbewijs mag hij hier niet staan. -/
theorem art1_enger_dan_kampeerwagen :
    (∀ v, art1_camper v = true → RegelingVoertuigen.art1_1_kampeerwagen v.kenmerken = true) ∧
    (let bus : Voertuig := { kenmerken := { woongedeelte := some RegelingVoertuigen.voorbeeldWoongedeelte } }
     RegelingVoertuigen.art1_1_kampeerwagen bus.kenmerken = true ∧ art1_camper bus = false) := by
  refine ⟨fun v h => ?_, by decide⟩
  simp only [art1_camper, Bool.and_eq_true] at h
  simp [RegelingVoertuigen.art1_1_kampeerwagen, h.2]

/-- Iemand staat met een voertuig op een van de locaties. -/
structure Verblijf where
  locatie : Option Locatie
  voertuig : Voertuig
  inParkeervak : Bool := true
  /-- Het aantal achtereenvolgende dagen. -/
  dagen : Nat
  /-- Art. 4 lid 2: het campergeld is betaald en de aanwijzingen op het bord zijn gevolgd. -/
  volgtBord : Bool := true
  deriving DecidableEq, Repr

/-- Art. 3 lid 2: "ten hoogste drie achtereenvolgende dagen". -/
@[artikel "3" 2]
def art3_lid2_maxDagen : Nat := 3

/-- Art. 3: het besluit staat dit verblijf toe. -/
@[artikel "3"]
def art3_toegestaan (v : Verblijf) : Bool :=
  v.locatie.isSome && art1_camper v.voertuig && v.inParkeervak && decide (v.dagen ≤ art3_lid2_maxDagen)

/-- Art. 4: de nadere regels: in een parkeervak staan, betalen en de aanwijzingen op het bord volgen. -/
@[artikel "4"]
def art4_nageleefd (v : Verblijf) : Bool := v.inParkeervak && v.volgtBord

/-- Een camper in een vak mag drie dagen blijven, geen vier. Naast het vak, elders of met een omgebouwde bus mag het niet. Wie niet betaalt,
blijft binnen art. 3 maar schendt art. 4. -/
theorem art3_voorbeelden (l : Locatie) :
    let camper : Voertuig := { kenmerken := { categorieMSubcategorieSA := true } }
    let v : Verblijf := { locatie := some l, voertuig := camper, dagen := 3 }
    art3_toegestaan v = true ∧ art3_toegestaan { v with dagen := 4 } = false ∧
    art3_toegestaan { v with inParkeervak := false } = false ∧ art3_toegestaan { v with locatie := none } = false ∧
    art3_toegestaan { v with voertuig := { kenmerken := {} } } = false ∧
    art3_toegestaan { v with volgtBord := false } = true ∧ art4_nageleefd { v with volgtBord := false } = false := by
  cases l <;> decide

end Wetgeving.CamperplaatsenNissewaard
