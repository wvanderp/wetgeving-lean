import ApvNissewaard.H2.Lokaal

namespace Apv.H2

open Apv

/-- APV 2:35: beslotenheid speelt geen rol bij beroeps- of bedrijfsmatig nachtverblijf. -/
def art2_35_inrichting (ruimte beroepsOfBedrijfsmatig nachtverblijf kamperen : Prop) : Prop :=
  ruimte ∧ beroepsOfBedrijfsmatig ∧ (nachtverblijf ∨ kamperen)

/-- Gebeurtenissen waarvoor APV 2:36 een kennisgeving verlangt. -/
inductive Art2_36_Gebeurtenis where
  | oprichting | overname | verplaatsing | eindeExploitatie | eindeFeitelijkeLeiding

/-- APV 2:36: schriftelijk aan de burgemeester binnen drie dagen. -/
def art2_36_nageleefd (_ : Art2_36_Gebeurtenis) (gebeurtenis melding : Dag)
    (schriftelijkAanBurgemeester : Prop) : Prop :=
  schriftelijkAanBurgemeester ∧ gebeurtenis ≤ melding ∧ melding ≤ gebeurtenis + 3

/-- APV 2:36a: de gast of kampeerder verstrekt alle gegevens naar waarheid. -/
def art2_36a_nageleefd (aanExploitantOfLeidinggevende naam woonplaats aankomst vertrek
    naarWaarheid : Prop) : Prop :=
  aanExploitantOfLeidinggevende ∧ naam ∧ woonplaats ∧ aankomst ∧ vertrek ∧ naarWaarheid

/-- APV 2:37a b: alleenstaande of ten minste twee personen met een gemeenschappelijke huishouding. -/
def art2_37a_huishouden (personen : Nat) (gemeenschappelijk : Prop) : Prop :=
  personen = 1 ∨ (2 ≤ personen ∧ gemeenschappelijk)

/-- APV 2:37a a: begrip kamerverhuurbedrijf. De logiesbegrippen komen uit het Bouwbesluit. -/
def art2_37a_kamerverhuurbedrijf (gebouwOfDeel bedrijfsmatigeVerhuur logiesgebouw
    logiesverblijf apartHoofdverblijfBuitenHuishouden : Prop) : Prop :=
  gebouwOfDeel ∧ bedrijfsmatigeVerhuur ∧ ¬ logiesgebouw ∧ ¬ logiesverblijf ∧
    apartHoofdverblijfBuitenHuishouden

/-- APV 2:37b lid 4 b: de cumulatieve voorwaarden voor verhuur in de eigen woning. -/
def art2_37b_lid4b_vrij (personenPerRuimte : List Nat) (aandeelEigenGebruik : Nat)
    (volledigEigendom zelfBewoond ingeschreven voorzieningenGedeeld : Prop) : Prop :=
  personenPerRuimte.length ≤ 2 ∧ (∀ n ∈ personenPerRuimte, n ≤ 1) ∧
    50 ≤ aandeelEigenGebruik ∧ volledigEigendom ∧ zelfBewoond ∧ ingeschreven ∧
    voorzieningenGedeeld

/-- APV 2:37b leden 1 en 4: vergunningplicht op aangewezen plaatsen, met beide vrijstellingen. -/
def art2_37b_verboden (kamerverhuurbedrijf aangewezen vergunning
    doelmatigGebruikteBijzondereWoonvorm vrijstellingEigenWoning : Prop) : Prop :=
  overtreding (kamerverhuurbedrijf ∧ aangewezen)
    (vergunning ∨ doelmatigGebruikteBijzondereWoonvorm ∨ vrijstellingEigenWoning)

/-- APV 2:37b lid 2: het college kan de aanvraag nader regelen. -/
def art2_37b_lid2_kanRegelsStellen (betreftVergunningaanvraag : Prop) : Prop :=
  betreftVergunningaanvraag

/-- APV 2:37b lid 3: verplichte weigering door het college. -/
def art2_37b_lid3_moetWeigeren (ontoelaatbareWoonOfLeefsituatie strijdOmgevingsplan : Prop) : Prop :=
  ontoelaatbareWoonOfLeefsituatie ∨ strijdOmgevingsplan

/-- APV 2:37b lid 5: geen positieve fictieve beschikking bij de vergunning van lid 1. -/
def art2_37b_lid5_lexSilentioPositivo : Bool := false

/-- APV 2:37c: aanvullende intrekkingsgrond naast 1:6. -/
def art2_37c_kanIntrekken (grondArt1_6 ontoelaatbareWoonOfLeefsituatie
    ontoelaatbareAantastingOrde : Prop) : Prop :=
  grondArt1_6 ∨ ontoelaatbareWoonOfLeefsituatie ∨ ontoelaatbareAantastingOrde

/-- APV 2:37d: de kalenderdeadline is vier maanden na inwerkingtreding van de afdeling. -/
def art2_37d_nageleefd (bestaandeExploitatie : Prop) (inwerkingtreding uitersteDag : Dag)
    (aanvraag : Option Dag) : Prop :=
  bestaandeExploitatie → ∃ d, aanvraag = some d ∧ inwerkingtreding ≤ d ∧ d ≤ uitersteDag

end Apv.H2
