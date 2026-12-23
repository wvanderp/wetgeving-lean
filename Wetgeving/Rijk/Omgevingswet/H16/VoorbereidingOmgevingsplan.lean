import Basis.Verwijzing
import Basis.Tijd
import Wetgeving.Rijk.Omgevingswet.H02.Omgevingsplan

/-!
# Omgevingswet, art. 16.29 en 16.30: voorbereiding van een omgevingsplan

Voor APV 3:7 lid 1 onder k: weigering bij strijd met "het omgevingsplan of een bekendgemaakte
ontwerpwijziging daarvan". Toestand `BWBR0037885_2024-01-01_0`.
-/

namespace Wetgeving.Omgevingswet

/-- Een ontwerp tot wijziging van het omgevingsplan. Art. 16.30 lid 1 verklaart afdeling 3.4 Awb
van toepassing: het ontwerp ligt ter inzage (Awb 3:11) na een kennisgeving (Awb 3:12). -/
structure Ontwerpwijziging (Locatie Activiteit : Type) where
  /-- Het plan zoals het zou luiden na de wijziging. -/
  gewijzigdPlan : Omgevingsplan Locatie Activiteit
  /-- Dag van de kennisgeving van het ontwerp (Awb 3:12). -/
  kennisgeving : Option Dag := none
  /-- Dag waarop het ontwerp ter inzage is gelegd (Awb 3:11). -/
  terInzage : Option Dag := none

variable {L A : Type}

/-- Art. 16.30 lid 1: het ontwerp is op deze dag bekendgemaakt. De kennisgeving van alleen het
*voornemen* (art. 16.29) telt niet: dan is er nog geen ontwerp. -/
@[artikel "16.30" 1]
def art16_30_ontwerpBekendgemaakt (o : Ontwerpwijziging L A) (nu : Dag) : Bool :=
  o.kennisgeving.any (· ≤ nu) && o.terInzage.any (· ≤ nu)

/-- Koppelpunt voor APV 3:7 lid 1 onder k: strijd met het geldende plan of met een bekendgemaakte
ontwerpwijziging. -/
@[artikel "16.30"]
def art16_30_strijdMetPlanOfOntwerp (p : Omgevingsplan L A) (ontwerpen : List (Ontwerpwijziging L A))
    (nu : Dag) (l : L) (a : A) : Bool :=
  art2_4_strijdMetOmgevingsplan p l a ||
    ontwerpen.any fun o => art16_30_ontwerpBekendgemaakt o nu &&
      art2_4_strijdMetOmgevingsplan o.gewijzigdPlan l a

/-- APV 3:9 lid 1 onder g noemt alleen het geldende plan. Een ontwerpwijziging kan een vergunning
dus wel tegenhouden (3:7), maar een verleende vergunning niet laten intrekken (3:9). -/
theorem art16_30_ontwerp_ruimer_dan_plan (p : Omgevingsplan L A)
    (os : List (Ontwerpwijziging L A)) (nu : Dag) (l : L) (a : A)
    (h : art2_4_strijdMetOmgevingsplan p l a = true) :
    art16_30_strijdMetPlanOfOntwerp p os nu l a = true := by
  simp [art16_30_strijdMetPlanOfOntwerp, h]

end Wetgeving.Omgevingswet
