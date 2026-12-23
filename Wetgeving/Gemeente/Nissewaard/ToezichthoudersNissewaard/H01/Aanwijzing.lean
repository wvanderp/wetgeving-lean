import Basis.Looptijd
import Wetgeving.Rijk.Gemeentewet.H01.Gemeentebestuur
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.Toezicht
import Wetgeving.Rijk.RegelingDomeinlijstenBoa.H01.Domeinen

/-!
# Aanwijzing van toezichthouders voor de APV Nissewaard (APV 6:2 lid 2)

Drie besluiten die op 9 februari 2024 gelden:

* Staatsbosbeheer: CVDR639300/1 (31 maart 2020; Gemeenteblad 2020, 93434).
* Onbezoldigde ambtenaren van team VTH: CVDR657814/1 (4 mei 2021; Gemeenteblad 2021, 156155).
* Regionaal Operationeel Bestuurlijk Team (ROBT): CVDR692941/1 (21 februari 2023; Gemeenteblad
  2023, 86594).
-/

namespace Wetgeving.ToezichthoudersNissewaard

open Gemeentewet (Orgaan)

/-- De aangewezen groepen. -/
inductive Groep where
  /-- Boa's (art. 142 Sv) in dienst van Staatsbosbeheer. -/
  | boaStaatsbosbeheer
  /-- Onbezoldigde ambtenaren van het team Vergunningen, Toezicht en Handhaving. -/
  | onbezoldigdTeamVTH
  /-- Medewerkers van het ROBT, onderdeel van het RIEC Rotterdam. -/
  | medewerkerROBT
  deriving DecidableEq, Repr

/-- Wie de aanwijzing deed. -/
def Groep.organen : Groep → List Orgaan
  | .boaStaatsbosbeheer => [.college]
  | .onbezoldigdTeamVTH | .medewerkerROBT => [.college, .burgemeester]

/-- Vanaf wanneer de aanwijzing geldt; geen van de besluiten kent een einddatum. -/
def Groep.looptijd : Groep → Looptijd
  | .boaStaatsbosbeheer => ⟨⟨2020, 4, 15⟩, none⟩
  | .onbezoldigdTeamVTH => ⟨⟨2021, 5, 21⟩, none⟩
  | .medewerkerROBT => ⟨⟨2023, 3, 2⟩, none⟩

/-- De regelingen waarop de besluiten toezicht opdragen, voor zover zij die bij naam noemen,
en de voorschriften van Domein I van de Regeling domeinlijsten, waarnaar het ROBT-besluit verwijst. -/
inductive Regeling where
  | apvNissewaard
  | wetOpDeKansspelen
  | parkeerverordening
  | afvalstoffenverordening
  | marktverordening
  | winkeltijdenverordening
  | wabo
  | wetBasisregistratiePersonen
  | verordeningToegangWoningmarkt
  | verordeningWoonruimtebemiddeling
  /-- Een voorschrift uit Domein I (Openbare ruimte). -/
  | domeinI (voorschrift : RegelingDomeinlijstenBoa.DomeinI_Voorschrift)
  deriving DecidableEq, Repr

/-- Het opgedragen toezicht per groep. -/
def Groep.belastMet : Groep → Regeling → Bool
  | .boaStaatsbosbeheer, r => r == .apvNissewaard
  | .onbezoldigdTeamVTH, r =>
      [.wetOpDeKansspelen, .apvNissewaard, .parkeerverordening, .afvalstoffenverordening,
        .marktverordening, .winkeltijdenverordening].contains r
  | .medewerkerROBT, .domeinI v => RegelingDomeinlijstenBoa.domeinI_omvat v
  | .medewerkerROBT, r =>
      [.wabo, .wetBasisregistratiePersonen, .afvalstoffenverordening, .apvNissewaard,
        .verordeningToegangWoningmarkt, .winkeltijdenverordening,
        .verordeningWoonruimtebemiddeling].contains r

/-- Geldt de aanwijzing op datum `op` voor deze regeling en deze plek? Staatsbosbeheer is alleen
aangewezen voor gebieden die het beheert of bezit (`gebiedVanSBB`). -/
def aanwijzingOmvat (g : Groep) (r : Regeling) (op : Datum) (gebiedVanSBB : Bool) : Bool :=
  g.looptijd.geldtOp op && g.belastMet r && (g != .boaStaatsbosbeheer || gebiedVanSBB)

/-- Toezicht op de APV. Koppelpunt voor `besluitGeldtEnOmvatVoorschrift` in
`Wetgeving.APVNissewaard2020.H6.art6_2_toezichtOpVoorschrift`: de besluiten omvatten de hele APV, dus het maakt niet uit
om welk voorschrift het gaat. -/
def omvatApvVoorschrift (g : Groep) (op : Datum) (gebiedVanSBB : Bool) : Bool :=
  aanwijzingOmvat g .apvNissewaard op gebiedVanSBB

/-- Awb 5:11: de aangewezene is toezichthouder krachtens wettelijk voorschrift. -/
theorem awb5_11 (g : Groep) (op : Datum) (sbb : Bool) :
    Awb.art5_11_toezichthouder (some (.krachtensWettelijkVoorschrift (g.looptijd.geldtOp op)))
      (fun r => g.belastMet r && (g != .boaStaatsbosbeheer || sbb)) .apvNissewaard =
    omvatApvVoorschrift g op sbb := by
  simp only [Awb.art5_11_toezichthouder, omvatApvVoorschrift, aanwijzingOmvat]
  cases g.belastMet .apvNissewaard <;> cases g.looptijd.geldtOp op <;> simp

/-- Op de peildatum gelden alle drie; een boa van Staatsbosbeheer is buiten de eigen gebieden geen
toezichthouder. -/
theorem opPeildatum : omvatApvVoorschrift .boaStaatsbosbeheer peildatum true = true ∧
    omvatApvVoorschrift .boaStaatsbosbeheer peildatum false = false ∧
    omvatApvVoorschrift .onbezoldigdTeamVTH peildatum false = true ∧
    omvatApvVoorschrift .medewerkerROBT peildatum false = true := by decide

/-- Alleen het team VTH is met name belast met de Marktverordening (art. 16 daarvan). -/
theorem markt_alleenVTH (g : Groep) :
    g.belastMet .marktverordening = true ↔ g = .onbezoldigdTeamVTH := by cases g <;> decide

/-- Via Domein I ziet het ROBT ook toe op de Alcoholwet en de Winkeltijdenwet; de andere groepen niet. -/
theorem domeinI_alleenROBT (g : Groep) :
    (g.belastMet (.domeinI .alcoholwet) = true ↔ g = .medewerkerROBT) ∧
    (g.belastMet (.domeinI .winkeltijdenwet) = true ↔ g = .medewerkerROBT) := by
  cases g <;> decide

end Wetgeving.ToezichthoudersNissewaard
