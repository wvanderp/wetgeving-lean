import Basis.Looptijd
import Wetgeving.Rijk.Gemeentewet.H01.Gemeentebestuur
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.Toezicht
import Wetgeving.Rijk.RegelingDomeinlijstenBoa.H01.Domeinen
import Wetgeving.Rijk.WetAlgemeneBepalingenOmgevingsrecht.Regeling
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Opsporingsambtenaren

/-!
# Aanwijzing van toezichthouders voor de APV Nissewaard (APV 6:2 lid 2)

Vier besluiten:

* Staatsbosbeheer: CVDR639300/1 (31 maart 2020; Gemeenteblad 2020, 93434).
* Onbezoldigde ambtenaren van team VTH: CVDR657814/1 (4 mei 2021; Gemeenteblad 2021, 156155).
* Regionaal Operationeel Bestuurlijk Team (ROBT), het oude besluit: CVDR692941/1 (21 februari 2023; Gemeenteblad
  2023, 86594), ingetrokken per 14 april 2026.
* ROBT 2026–2029: CVDR760300/1 (31 maart 2026; Gemeenteblad 2026, 167946, 13 april 2026).
-/

namespace Wetgeving.ToezichthoudersNissewaard

open Gemeentewet (Orgaan)

/-- De aangewezen groepen. -/
inductive Groep where
  /-- Boa's (art. 142 Sv) in dienst van Staatsbosbeheer. -/
  | boaStaatsbosbeheer
  /-- Onbezoldigde ambtenaren van het team Vergunningen, Toezicht en Handhaving. -/
  | onbezoldigdTeamVTH
  /-- Medewerkers van het ROBT, onderdeel van het RIEC Rotterdam, volgens het besluit van 2023. -/
  | medewerkerROBT
  /-- Boa's, toezichthouders en handhavers die voor het ROBT werken, volgens art. 1 van het besluit van 2026. -/
  | robt2026
  deriving DecidableEq, Repr

/-- Wie de aanwijzing deed. -/
def Groep.organen : Groep → List Orgaan
  | .boaStaatsbosbeheer => [.college]
  | .onbezoldigdTeamVTH | .medewerkerROBT | .robt2026 => [.college, .burgemeester]

/-- Vanaf wanneer de aanwijzing geldt. Geen van de besluiten noemt een einddatum. Het ROBT-besluit van 2023 is ingetrokken door dat van
2026 (art. 3), dat in werking trad op de dag na bekendmaking (art. 4). -/
def Groep.looptijd : Groep → Looptijd
  | .boaStaatsbosbeheer => ⟨⟨2020, 4, 15⟩, none⟩
  | .onbezoldigdTeamVTH => ⟨⟨2021, 5, 21⟩, none⟩
  | .medewerkerROBT => ⟨⟨2023, 3, 2⟩, some ⟨2026, 4, 13⟩⟩
  | .robt2026 => ⟨⟨2026, 4, 14⟩, none⟩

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
  | wetGoedVerhuurderschap
  | omgevingswet
  /-- Een voorschrift uit Domein I (Openbare ruimte). -/
  | domeinI (voorschrift : RegelingDomeinlijstenBoa.DomeinI_Voorschrift)
  deriving DecidableEq, Repr

/-- Het opgedragen toezicht per groep. Het besluit van 2026 noemt "alle wetten genoemd in de domeinlijst (…) van de betreffende" boa; wij
nemen een boa met Domein I, de openbare ruimte, die ook in de aanhef staat. Voor wie geen boa is, blijft dat onderdeel leeg. -/
def Groep.belastMet : Groep → Regeling → Bool
  | .boaStaatsbosbeheer, r => r == .apvNissewaard
  | .onbezoldigdTeamVTH, r =>
      [.wetOpDeKansspelen, .apvNissewaard, .parkeerverordening, .afvalstoffenverordening,
        .marktverordening, .winkeltijdenverordening].contains r
  | .medewerkerROBT, .domeinI v | .robt2026, .domeinI v => RegelingDomeinlijstenBoa.domeinI_omvat v
  | .medewerkerROBT, r =>
      [.wabo, .wetBasisregistratiePersonen, .afvalstoffenverordening, .apvNissewaard,
        .verordeningToegangWoningmarkt, .winkeltijdenverordening,
        .verordeningWoonruimtebemiddeling].contains r
  | .robt2026, r =>
      [.apvNissewaard, .afvalstoffenverordening, .wetBasisregistratiePersonen, .winkeltijdenverordening,
        .wetGoedVerhuurderschap, .omgevingswet, .wabo].contains r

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

/-- Op de peildatum gelden drie van de vier; een boa van Staatsbosbeheer is buiten de eigen gebieden geen
toezichthouder. Voor het ROBT geldt het besluit van 2026. -/
theorem opPeildatum : omvatApvVoorschrift .boaStaatsbosbeheer peildatum true = true ∧
    omvatApvVoorschrift .boaStaatsbosbeheer peildatum false = false ∧
    omvatApvVoorschrift .onbezoldigdTeamVTH peildatum false = true ∧
    omvatApvVoorschrift .medewerkerROBT peildatum false = false ∧
    omvatApvVoorschrift .robt2026 peildatum false = true := by decide

/-- Sinds 2 maart 2023 mag het ROBT zonder onderbreking toezicht houden op de APV, op elke dag op grond van precies één besluit. -/
theorem robt_sluitAan (op : Datum) (h : (⟨2023, 3, 2⟩ : Datum).nr ≤ op.nr) (sbb : Bool) :
    omvatApvVoorschrift .medewerkerROBT op sbb = !omvatApvVoorschrift .robt2026 op sbb := by
  have e : (⟨2026, 4, 14⟩ : Datum).nr = (⟨2026, 4, 13⟩ : Datum).nr + 1 := by decide
  by_cases h' : op.nr ≤ (⟨2026, 4, 13⟩ : Datum).nr
  · have : ¬ (⟨2026, 4, 14⟩ : Datum).nr ≤ op.nr := by rw [e]; exact Nat.not_le.2 (Nat.lt_succ_of_le h')
    simp [omvatApvVoorschrift, aanwijzingOmvat, Groep.looptijd, Looptijd.geldtOp, Groep.belastMet, h, h', this]
  · have : (⟨2026, 4, 14⟩ : Datum).nr ≤ op.nr := by rw [e]; exact Nat.lt_of_not_le h'
    simp [omvatApvVoorschrift, aanwijzingOmvat, Groep.looptijd, Looptijd.geldtOp, Groep.belastMet, h', this]

/-- **Bevinding.** De citeertitel zegt "2026-2029", maar geen artikel laat het besluit eindigen. Het geldt ook na 2029 door. -/
theorem robt2026_geenEinde (op : Datum) (h : (⟨2026, 4, 14⟩ : Datum).nr ≤ op.nr) :
    omvatApvVoorschrift .robt2026 op false = true := by
  simp [omvatApvVoorschrift, aanwijzingOmvat, Groep.looptijd, Looptijd.geldtOp, Groep.belastMet, h]

/-- Wat er in 2026 veranderde: toezicht op de Wet goed verhuurderschap en de Omgevingswet kwam erbij, dat op de twee woonverordeningen
verviel. -/
theorem robt_verschil (r : Regeling) :
    Groep.belastMet .robt2026 r ≠ Groep.belastMet .medewerkerROBT r ↔
      r ∈ [.wetGoedVerhuurderschap, .omgevingswet, .verordeningToegangWoningmarkt, .verordeningWoonruimtebemiddeling] := by
  cases r <;> simp [Groep.belastMet]

/-- **Bevinding.** Het besluit van 2026 noemt nog de Wabo, die ruim twee jaar eerder verviel. Het toezicht op de opvolger, de
Omgevingswet, staat er ook in. -/
theorem robt2026_vervallenWabo :
    WetAlgemeneBepalingenOmgevingsrecht.regeling.vervallen = some "2024-01-01" ∧
      (⟨2024, 1, 1⟩ : Datum).nr < (Groep.looptijd .robt2026).van.nr ∧
      Groep.belastMet .robt2026 .wabo = true ∧ Groep.belastMet .robt2026 .omgevingswet = true := by decide

/-- **Bevinding.** Art. 1 van het besluit van 2026 wijst ook aan voor "de opsporing van feiten". Dat kan een gemeentebestuur niet geven:
wie geen titel van art. 142 Sv heeft, is na de aanwijzing wel toezichthouder, maar spoort nog steeds niets op. -/
theorem robt2026_geenOpsporing (boa : WetboekVanStrafvordering.Boa Regeling) (h : boa.titel = none) (r : Regeling) :
    WetboekVanStrafvordering.art142_opsporingsbevoegd boa r = false ∧
      omvatApvVoorschrift .robt2026 peildatum false = true :=
  ⟨by simp [WetboekVanStrafvordering.art142_opsporingsbevoegd, h], by decide⟩

/-- Alleen het team VTH is met name belast met de Marktverordening (art. 16 daarvan). -/
theorem markt_alleenVTH (g : Groep) :
    g.belastMet .marktverordening = true ↔ g = .onbezoldigdTeamVTH := by cases g <;> decide

/-- Via Domein I ziet het ROBT ook toe op de Alcoholwet en de Winkeltijdenwet; de andere groepen niet. -/
theorem domeinI_alleenROBT (g : Groep) :
    (g.belastMet (.domeinI .alcoholwet) = true ↔ g = .medewerkerROBT ∨ g = .robt2026) ∧
    (g.belastMet (.domeinI .winkeltijdenwet) = true ↔ g = .medewerkerROBT ∨ g = .robt2026) := by
  cases g <;> decide

end Wetgeving.ToezichthoudersNissewaard
