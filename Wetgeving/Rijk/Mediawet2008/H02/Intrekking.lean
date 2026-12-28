import Wetgeving.Rijk.Mediawet2008.H02.Erkenning
import Wetgeving.Rijk.Mediawet2008.H07.Sancties

/-!
# Mediawet 2008, art. 2.33: een voorlopige erkenning intrekken

Bron: BWBR0025028, toestand 2026-10-31. Art. 2.33, 2.138 lid 2 en 3, 2.154 lid 1 en 7.16a lid 1.
<https://wetten.overheid.nl/BWBR0025028/2026-10-31>

Bij lid 1 moet de minister intrekken; bij de andere leden kan het. Of de afweging dan klopt, staat in
`Samenhang/AlgemeneWetBestuursrecht.lean`.
-/

namespace Wetgeving.Mediawet2008

open Wetgeving.Kalender (jarenLater)

/-- Waarom de raad van bestuur van de NPO geld inhoudt (art. 2.154 lid 1). -/
@[artikel "2.154" 1]
inductive NpoSanctiegrond where
  /-- a: inbreuk op bindende besluiten van de raad van bestuur. -/
  | bindendBesluitGeschonden
  /-- b: naar de mening van de raad van bestuur onvoldoende uitvoering van de bereidheid tot samenwerking. -/
  | onvoldoendeSamenwerking
  deriving DecidableEq, Repr

/-- Een sanctie van de NPO (art. 2.154). -/
@[artikel "2.154" 1]
structure NpoSanctie where
  dag : Dag
  grond : NpoSanctiegrond
  /-- Het ingehouden deel van het budget in promille; `none` als het niet bekend is. -/
  promille : Option Nat := none
  ingetrokkenOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 2.154 lid 1: ten hoogste vijftien procent. -/
@[artikel "2.154" 1]
def NpoSanctie.binnenMaximum (s : NpoSanctie) : Bool := s.promille.all (· ≤ 150)

/-- De sanctie bestaat op deze dag, en is geldig opgelegd. -/
@[artikel "2.154" 1]
def NpoSanctie.staat (s : NpoSanctie) (op : Dag) : Bool :=
  s.binnenMaximum && decide (s.dag ≤ op) && s.ingetrokkenOp.all fun d => decide (op < d)

/-- Een verzoek van de raad van bestuur om in te trekken (art. 2.33 lid 4). -/
@[artikel "2.33" 4]
structure NpoVerzoek where
  dag : Dag
  /-- Onder b: naar de mening van de raad van bestuur schiet de samenwerking tekort. De mening van de raad telt, niet die van de minister. -/
  onvoldoendeSamenwerking : Bool
  deriving DecidableEq, Repr

/-- De tweede evaluatie van art. 2.184 lid 3 (art. 2.33 lid 3). -/
@[artikel "2.33" 3]
structure TweedeEvaluatie where
  dag : Dag
  onvoldoendeBijgedragen : Bool
  /-- Art. 2.31 lid 1: de Raad voor cultuur, het Commissariaat en de NPO zijn om advies gevraagd. -/
  adviesGevraagd : Bool
  deriving DecidableEq, Repr

/-- Wat de minister over een voorlopig erkende omroep weet. -/
structure Dossier where
  /-- De eerste dag van de erkenning. -/
  begin_ : Dag
  omroep : Aspirant
  commissariaat : List Besluit := []
  npoSancties : List NpoSanctie := []
  verzoek : Option NpoVerzoek := none
  evaluatie : Option TweedeEvaluatie := none
  /-- Art. 2.138 lid 1: gemeld dat de omroep na de periode commercieel verder wil. -/
  commercieelGemeld : Option Dag := none
  deriving DecidableEq, Repr

/-- De gronden van art. 2.33. -/
@[artikel "2.33"]
inductive Intrekkingsgrond where
  /-- Lid 1: voldoet niet meer aan de eisen. -/
  | eisen
  /-- Lid 2: twee sancties van het Commissariaat binnen een jaar. -/
  | tweeSancties
  /-- Lid 3: de tweede evaluatie is onvoldoende. -/
  | evaluatie
  /-- Lid 4 onder a: op verzoek, na twee sancties van de NPO. -/
  | npoSancties
  /-- Lid 4 onder b: op verzoek, wegens onvoldoende samenwerking. -/
  | samenwerking
  deriving DecidableEq, Repr

/-- Lid 1 zegt "trekt in", de andere leden "kan intrekken". -/
@[artikel "2.33" 1]
def Intrekkingsgrond.verplicht : Intrekkingsgrond → Bool
  | .eisen => true
  | _ => false

/-- Art. 2.138 lid 2 en 3: na de melding dat de omroep commercieel verder wil, geldt in het laatste jaar van de erkenning lid 1 van art. 2.33
niet, zolang zij zich daarop voorbereidt. -/
@[artikel "2.138" 2, artikel "2.138" 3]
def Dossier.commercieleOvergang (d : Dossier) (op : Dag) : Bool :=
  d.commercieelGemeld.any (fun m => decide (m ≤ op)) && erkenningLoopt d.begin_ op && decide (laatsteDagErkenning d.begin_ < jarenLater op 1)

/-- Art. 2.33 lid 1: de omroep voldoet niet meer aan art. 2.24 of art. 2.26 lid 1 onder f of g, of voldoet niet aan onder c. Het ledental en
het onderscheidende aanbod (onder b en d) staan er niet bij. -/
@[artikel "2.33" 1]
def Dossier.lid1 (d : Dossier) (op : Dag) : Bool :=
  !d.commercieleOvergang op && !(d.omroep.vereniging.voldoet && d.omroep.verzorgingOpgedragen && d.omroep.organisatie.voldoet &&
    decide (0 ≤ d.omroep.saldoReserve))

/-- Art. 2.33 lid 2: binnen een jaar ten minste twee sancties van het Commissariaat. -/
@[artikel "2.33" 2]
def Dossier.lid2 (l : Lezing) (d : Dossier) (op : Dag) : Bool :=
  tweeBinnenEenJaar ((d.commissariaat.filter (·.telt l op)).map (·.dag))

/-- Art. 2.33 lid 2 in de andere telling, waarin elke beboete overtreding een sanctie is. -/
@[artikel "2.33" 2]
def Dossier.lid2PerOvertreding (l : Lezing) (d : Dossier) (op : Dag) : Bool :=
  tweeBinnenEenJaar (d.commissariaat.flatMap fun b => List.replicate (b.teltPerOvertreding l op) b.dag)

/-- Art. 2.33 lid 3, eerste en tweede zin. -/
@[artikel "2.33" 3]
def Dossier.lid3 (d : Dossier) (op : Dag) : Bool :=
  d.evaluatie.any fun e => decide (e.dag ≤ op) && e.onvoldoendeBijgedragen && e.adviesGevraagd

/-- Art. 2.33 lid 4 onder a: er is een verzoek, en de NPO heeft binnen de erkenningperiode twee sancties opgelegd die er nog zijn. -/
@[artikel "2.33" 4]
def Dossier.lid4a (d : Dossier) (op : Dag) : Bool :=
  d.verzoek.any (fun v => decide (v.dag ≤ op)) &&
    decide (2 ≤ (d.npoSancties.filter fun s => s.staat op && decide (d.begin_ ≤ s.dag)).length)

/-- Art. 2.33 lid 4 onder b. -/
@[artikel "2.33" 4]
def Dossier.lid4b (d : Dossier) (op : Dag) : Bool :=
  d.verzoek.any fun v => decide (v.dag ≤ op) && v.onvoldoendeSamenwerking

/-- Art. 2.33: deze grond is er op deze dag. -/
@[artikel "2.33"]
def Dossier.grond (l : Lezing) (d : Dossier) (op : Dag) : Intrekkingsgrond → Bool
  | .eisen => d.lid1 op
  | .tweeSancties => d.lid2 l op
  | .evaluatie => d.lid3 op
  | .npoSancties => d.lid4a op
  | .samenwerking => d.lid4b op

/-- Alle gronden op deze dag, in de volgorde van de wet. -/
@[artikel "2.33"]
def Dossier.gronden (l : Lezing) (d : Dossier) (op : Dag) : List Intrekkingsgrond :=
  [.eisen, .tweeSancties, .evaluatie, .npoSancties, .samenwerking].filter (d.grond l op)

/-- Art. 2.33 lid 3, slot: bij intrekking na een evaluatie ligt de ingang hooguit een jaar na de bekendmaking. De andere leden noemen geen
tijdstip. -/
@[artikel "2.33" 3]
def art2_33_lid3_ingangInOrde (g : Intrekkingsgrond) (bekendgemaakt ingang : Dag) : Bool :=
  g != .evaluatie || decide (ingang ≤ jarenLater bekendgemaakt 1)

/-! ## Stellingen -/

/-- Een omroep die onder de 50.000 leden zakt of niets nieuws meer toevoegt, kreeg met dezelfde aanvraag geen erkenning, maar verliest haar er
niet door. -/
theorem ledenverlies_geenGrond (l : Lezing) (d : Dossier) (op : Dag) (n : Nat) (o : Bool) :
    ({ d with omroep := { d.omroep with leden := n, onderscheidend := o } } : Dossier).gronden l op = d.gronden l op ∧
      (n < art2_26_minimumleden → ({ d.omroep with leden := n } : Aspirant).inAanmerking = false) := by
  refine ⟨rfl, fun h => ?_⟩
  simp [Aspirant.inAanmerking, Nat.not_le.mpr h]

/-- Is de bedrijfsvoering niet op orde (art. 2.178), dan kan het Commissariaat een aanwijzing geven (art. 7.16a lid 1 onder b), maar moet de
minister ook meteen intrekken. De wet zegt niet dat de aanwijzing eerst komt. -/
@[artikel "7.16a" 1]
def art7_16a_aanwijzingMogelijk (o : Organisatie) (wanbeheer : Bool) : Bool := wanbeheer || !o.bedrijfsvoeringInOrde

theorem aanwijzing_naastPlicht (d : Dossier) (op : Dag) (h : art7_16a_aanwijzingMogelijk d.omroep.organisatie false = true)
    (hc : d.commercieleOvergang op = false) : d.lid1 op = true := by
  simp only [art7_16a_aanwijzingMogelijk, Bool.false_or, Bool.not_eq_true'] at h
  simp [Dossier.lid1, hc, Organisatie.voldoet, h]

/-- Een negatieve reserve of een ondeugdelijke administratie is elk op zichzelf genoeg voor de plicht om in te trekken. -/
theorem lid1_eenGebrekVolstaat (d : Dossier) (op : Dag) (hc : d.commercieleOvergang op = false)
    (h : d.omroep.saldoReserve < 0 ∨ d.omroep.organisatie.administratie = false) : d.lid1 op = true := by
  rcases h with h | h
  · simp [Dossier.lid1, hc, Int.not_le.mpr h]
  · simp [Dossier.lid1, hc, Organisatie.voldoet, Organisatie.bedrijfsvoeringInOrde, h]

/-- De NPO mag vijftien procent inhouden, niet meer; een te hoge sanctie telt niet mee voor art. 2.33 lid 4. -/
theorem npoSanctie_grens (dag op : Dag) (g : NpoSanctiegrond) (h : dag ≤ op) :
    (NpoSanctie.mk dag g (some 150) none).staat op = true ∧ (NpoSanctie.mk dag g (some 151) none).staat op = false := by
  simp [NpoSanctie.staat, NpoSanctie.binnenMaximum, h]

/-- Wie commercieel verder wil, is alleen in het laatste jaar beschermd tegen lid 1. Voor de periode vanaf 2022 begint dat op 1 januari 2028, hoe
vroeg de melding ook was. -/
theorem commercieel_laatsteJaar (d : Dossier) (hb : d.begin_ = Datum.nr ⟨2022, 1, 1⟩) (hm : d.commercieelGemeld = some (Datum.nr ⟨2026, 9, 1⟩)) :
    d.commercieleOvergang (Datum.nr ⟨2027, 12, 31⟩) = false ∧ d.commercieleOvergang (Datum.nr ⟨2028, 1, 1⟩) = true := by
  simp only [Dossier.commercieleOvergang, hb, hm]
  decide +kernel

/-- De lezing van "sanctie als bedoeld in titel 7.2" raakt alleen lid 2. De andere vier gronden hangen er niet van af. -/
theorem lezing_raaktAlleenLid2 (d : Dossier) (op : Dag) (g : Intrekkingsgrond) (h : g ≠ .tweeSancties) (l l' : Lezing) :
    d.grond l op g = d.grond l' op g := by
  cases g <;> first | exact absurd rfl h | rfl

/-- Zonder verzoek van de NPO kan de minister niet ingrijpen om de samenwerking, hoeveel sancties de NPO ook oplegde. -/
theorem zonderVerzoek (l : Lezing) (d : Dossier) (op : Dag) (h : d.verzoek = none) :
    d.grond l op .npoSancties = false ∧ d.grond l op .samenwerking = false := by
  simp [Dossier.grond, Dossier.lid4a, Dossier.lid4b, h]

/-- Een langere lijst dagen bevat nog steeds hetzelfde paar. -/
theorem tweeBinnenEenJaar_mono {k m : List Dag} (h : k.Sublist m) (hk : tweeBinnenEenJaar k = true) : tweeBinnenEenJaar m = true := by
  induction h with
  | slnil => exact hk
  | cons _ _ ih => simp [tweeBinnenEenJaar, ih hk]
  | cons_cons _ hs ih =>
    simp only [tweeBinnenEenJaar, Bool.or_eq_true, List.any_eq_true] at hk ⊢
    rcases hk with ⟨x, hx, hb⟩ | hk
    · exact .inl ⟨x, hs.subset hx, hb⟩
    · exact .inr (ih hk)

/-- **De twee sancties verjaren niet als grond.** Vallen zij niet weg, dan kan de minister er ook jaren later nog op intrekken: "binnen een jaar"
gaat over de tijd tussen de sancties, niet over de tijd tot de intrekking. -/
theorem lid2_verjaartNiet (l : Lezing) (d : Dossier) (op later : Dag) (h : op ≤ later) (hv : ∀ b ∈ d.commissariaat, b.vervallenOp = none)
    (h2 : d.lid2 l op = true) : d.lid2 l later = true := by
  refine tweeBinnenEenJaar_mono (List.Sublist.map _ ?_) h2
  have e : ∀ x, d.commissariaat.filter (·.telt l x) =
      (d.commissariaat.filter fun b => decide (b.dag ≤ x) && b.overtredingen.any (b.maatregel.telt l)) := by
    intro x
    apply List.filter_congr
    intro b hb
    simp [Besluit.telt, hv b hb]
  have f : (d.commissariaat.filter fun b => decide (b.dag ≤ op) && b.overtredingen.any (b.maatregel.telt l)) =
      (d.commissariaat.filter fun b => decide (b.dag ≤ later) && b.overtredingen.any (b.maatregel.telt l)).filter
        (fun b => decide (b.dag ≤ op)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro b _
    by_cases hb : b.dag ≤ op
    · simp [hb, Nat.le_trans hb h]
    · simp [hb]
  rw [e, e, f]
  exact List.filter_sublist

end Wetgeving.Mediawet2008
