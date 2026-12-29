import Basis.Verwijzing
import Basis.Looptijd

/-!
# Regeling zorgverzekering: art. 2.1 onder k en vijf geneesmiddelen uit bijlage 0

Bron: BWBR0018715, toestand 23 december 2026. <https://wetten.overheid.nl/BWBR0018715/2026-12-23>. Voor de vorige versies de toestanden van
15 en 22 december 2026.

Bijlage 0 noemt dure geneesmiddelen die niet verzekerd zijn, met per middel de toepassingen die dat wel zijn, vaak tot een datum. Hier staan de
vijf middelen die op 22 en 23 december 2026 veranderden: venetoclax, durvalumab, ipilimumab, tremelimumab en sintilimab. De andere middelen
uit de bijlage zijn niet uitgewerkt.

"Verzekerd" betekent hier alleen: niet uitgesloten door art. 2.1 onder k. Of iemand de behandeling krijgt, hangt ook af van de rest van het
Besluit zorgverzekering, zoals de stand van de wetenschap en praktijk. Dat besluit staat niet in Lean.
-/

namespace Wetgeving.RegelingZorgverzekering

inductive Middel where
  | venetoclax | durvalumab | ipilimumab | tremelimumab | sintilimab
  deriving DecidableEq, Repr

/-- De behandelingen die bijlage 0 bij deze middelen noemt. CLL: chronische lymfatische leukemie. -/
@[artikel "2.1"]
inductive Behandeling where
  /-- Venetoclax a en b: alleen dit middel, bij CLL na of zonder mogelijkheid van een B-celreceptorremmer. -/
  | venetoclaxAlleen
  /-- Venetoclax c: met rituximab, bij CLL na ten minste een eerdere behandeling. -/
  | venetoclaxRituximab
  /-- Venetoclax d: met obinutuzumab, bij CLL die niet eerder is behandeld. `fit`: de patiënt is fit; `afwijking17p`: een 17p-depletie of
  TP53-mutatie. -/
  | venetoclaxObinutuzumab (fit afwijking17p : Bool)
  /-- Venetoclax e: met een hypomethylerend middel, bij nieuwe acute myeloïde leukemie zonder intensieve chemotherapie. -/
  | venetoclaxHypomethylerend
  /-- Venetoclax f: met acalabrutinib, bij CLL die niet eerder is behandeld. -/
  | venetoclaxAcalabrutinib
  /-- Venetoclax f: met ibrutinib, bij CLL die niet eerder is behandeld. -/
  | venetoclaxIbrutinib
  /-- Durvalumab a: lokaal gevorderde niet-kleincellige longkanker na chemoradiotherapie. -/
  | durvalumabNietKleincellig
  /-- Durvalumab b: uitgebreide kleincellige longkanker, met etoposide en carboplatine of cisplatine. -/
  | durvalumabUitgebreidKleincellig
  /-- Durvalumab d: beperkt stadium kleincellige longkanker na chemoradiotherapie. -/
  | durvalumabBeperktKleincellig
  /-- Durvalumab c en tremelimumab: samen, bij gevorderde leverkanker; `middel` is het middel waar het om gaat. -/
  | durvalumabTremelimumab (tremelimumab : Bool)
  /-- Ipilimumab a, b en f: melanoom. -/
  | ipilimumabMelanoom
  /-- Ipilimumab c: gevorderd heldercellig niercelcarcinoom. -/
  | ipilimumabNiercel
  /-- Ipilimumab d: gemetastaseerd niet-kleincellig longcarcinoom. -/
  | ipilimumabLong
  /-- Ipilimumab e: maligne pleuraal mesothelioom (longvlies). -/
  | ipilimumabPleuraal
  /-- Ipilimumab g: colorectaalcarcinoom met een bepaald genetisch kenmerk. -/
  | ipilimumabColorectaal
  /-- Ipilimumab h: maligne peritoneaal mesothelioom (buikvlies). -/
  | ipilimumabPeritoneaal
  /-- Elke andere toepassing van een middel. -/
  | anders (m : Middel)
  deriving DecidableEq, Repr

/-- Hoelang een toepassing is uitgezonderd van de uitsluiting. -/
inductive Uitzondering where
  | geen
  | blijvend
  /-- "tot": de genoemde dag zelf telt niet meer mee. -/
  | tot (d : Datum)
  deriving DecidableEq, Repr

def Uitzondering.geldtOp (d : Datum) : Uitzondering → Bool
  | .geen => false
  | .blijvend => true
  | .tot e => decide (d.nr < e.nr)

/-- Bijlage 0, onderdelen 14, 18 en 19, en de onderdelen over tremelimumab en sintilimab, sinds 23 december 2026. -/
@[artikel "2.1"]
def bijlage0 : Behandeling → Uitzondering
  | .venetoclaxAlleen | .ipilimumabMelanoom => .blijvend
  | .venetoclaxRituximab | .venetoclaxHypomethylerend | .venetoclaxAcalabrutinib | .venetoclaxIbrutinib => .tot ⟨2031, 1, 1⟩
  | .venetoclaxObinutuzumab fit afwijking17p => if fit || afwijking17p then .geen else .tot ⟨2031, 1, 1⟩
  | .durvalumabNietKleincellig | .durvalumabBeperktKleincellig | .durvalumabTremelimumab _ => .tot ⟨2032, 1, 1⟩
  | .durvalumabUitgebreidKleincellig => .tot ⟨2028, 1, 1⟩
  | .ipilimumabNiercel | .ipilimumabLong | .ipilimumabPleuraal => .tot ⟨2027, 1, 1⟩
  | .ipilimumabColorectaal | .ipilimumabPeritoneaal => .tot ⟨2032, 1, 1⟩
  | .anders _ => .geen

/-- De bijlage zoals zij gold op 21 december 2026. Sintilimab stond er niet in, en was dus niet uitgesloten; tremelimumab zou pas vanaf
1 januari 2032 worden uitgesloten. -/
def bijlage0Tot22December2026 : Behandeling → Uitzondering
  | .venetoclaxRituximab | .venetoclaxHypomethylerend | .venetoclaxAcalabrutinib | .venetoclaxIbrutinib | .venetoclaxObinutuzumab _ _ =>
    .tot ⟨2027, 1, 1⟩
  | .durvalumabBeperktKleincellig | .ipilimumabPeritoneaal => .geen
  | .anders .sintilimab => .blijvend
  | .anders .tremelimumab => .tot ⟨2032, 1, 1⟩
  | b => bijlage0 b

/-- Op welke dag veranderde de bijlage voor deze behandeling? Venetoclax op 22 december 2026, de rest op 23 december. -/
def gewijzigdOp : Behandeling → Datum
  | .venetoclaxAlleen | .venetoclaxRituximab | .venetoclaxObinutuzumab _ _ | .venetoclaxHypomethylerend | .venetoclaxAcalabrutinib
  | .venetoclaxIbrutinib | .anders .venetoclax => ⟨2026, 12, 22⟩
  | _ => ⟨2026, 12, 23⟩

/-- Art. 2.1 onder k: is de behandeling op die dag niet uitgesloten? Geldt voor dagen vanaf 15 december 2026. -/
@[artikel "2.1"]
def art2_1_k_verzekerd (b : Behandeling) (d : Datum) : Bool :=
  (if d.nr < (gewijzigdOp b).nr then bijlage0Tot22December2026 b else bijlage0 b).geldtOp d

vereist Zorgverzekeringswet voor art2_1_k_verzekerd omdat "de prestaties van de zorgverzekering"

/-! ## Wat er deze week veranderde -/

/-- **Zonder de wijziging van 22 december was venetoclax in combinatie op 1 januari 2027 niet meer verzekerd.** Nu is dat voor vier van de vijf
combinaties tot 2031 geregeld. -/
theorem venetoclax_verlengd (b : Behandeling)
    (h : b ∈ [.venetoclaxRituximab, .venetoclaxHypomethylerend, .venetoclaxAcalabrutinib, .venetoclaxIbrutinib]) :
    (bijlage0Tot22December2026 b).geldtOp ⟨2027, 1, 1⟩ = false ∧ art2_1_k_verzekerd b ⟨2027, 1, 1⟩ = true ∧
      art2_1_k_verzekerd b ⟨2030, 12, 31⟩ = true ∧ art2_1_k_verzekerd b ⟨2031, 1, 1⟩ = false := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h <;> subst h <;> decide +kernel

/-- **Voor fitte patiënten is de combinatie met obinutuzumab juist vervallen**, tien dagen eerder dan de oude tekst zei. Hetzelfde geldt bij een
17p-depletie of TP53-mutatie. -/
theorem venetoclax_obinutuzumab (fit afwijking17p : Bool) (h : fit = true ∨ afwijking17p = true) :
    art2_1_k_verzekerd (.venetoclaxObinutuzumab fit afwijking17p) ⟨2026, 12, 21⟩ = true ∧
      art2_1_k_verzekerd (.venetoclaxObinutuzumab fit afwijking17p) ⟨2026, 12, 22⟩ = false := by
  cases fit <;> cases afwijking17p <;> first | decide +kernel | simp at h

/-- Zij kunnen op die dag nog wel de combinatie met ibrutinib of acalabrutinib krijgen: die stelt de eis van "niet-fit" niet. -/
theorem venetoclax_alternatief : art2_1_k_verzekerd .venetoclaxIbrutinib ⟨2026, 12, 22⟩ = true ∧
    art2_1_k_verzekerd .venetoclaxAcalabrutinib ⟨2026, 12, 22⟩ = true := by decide +kernel

/-- **Drie toepassingen van ipilimumab lopen op 1 januari 2027 af.** De wijziging van 23 december verlengt ze niet. -/
theorem ipilimumab_looptAf (b : Behandeling) (h : b ∈ [.ipilimumabNiercel, .ipilimumabLong, .ipilimumabPleuraal]) :
    art2_1_k_verzekerd b ⟨2026, 12, 31⟩ = true ∧ art2_1_k_verzekerd b ⟨2027, 1, 1⟩ = false := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h <;> subst h <;> decide +kernel

/-- Daardoor wordt mesothelioom van het buikvlies vanaf 2027 wel vergoed en dat van het longvlies niet meer. -/
theorem mesothelioom : art2_1_k_verzekerd .ipilimumabPeritoneaal ⟨2027, 1, 1⟩ = true ∧
    art2_1_k_verzekerd .ipilimumabPleuraal ⟨2027, 1, 1⟩ = false := by decide +kernel

/-- **Er kwamen op 23 december ook uitsluitingen bij.** Sintilimab, en tremelimumab buiten leverkanker, waren de dag ervoor nog niet
uitgesloten. -/
theorem nieuweUitsluitingen (m : Middel) (h : m = .sintilimab ∨ m = .tremelimumab) :
    art2_1_k_verzekerd (.anders m) ⟨2026, 12, 22⟩ = true ∧ art2_1_k_verzekerd (.anders m) ⟨2026, 12, 23⟩ = false := by
  rcases h with h | h <;> subst h <;> decide +kernel

/-- Twee toepassingen kwamen er op 23 december bij. -/
theorem nieuweToepassingen (b : Behandeling) (h : b = .durvalumabBeperktKleincellig ∨ b = .ipilimumabPeritoneaal) :
    art2_1_k_verzekerd b ⟨2026, 12, 22⟩ = false ∧ art2_1_k_verzekerd b ⟨2026, 12, 23⟩ = true := by
  rcases h with h | h <;> subst h <;> decide +kernel

/-- Durvalumab en tremelimumab zijn bij leverkanker even lang verzekerd: de een heeft zonder de ander geen zin. -/
theorem leverkanker_gelijk (d : Datum) :
    art2_1_k_verzekerd (.durvalumabTremelimumab true) d = art2_1_k_verzekerd (.durvalumabTremelimumab false) d := rfl

end Wetgeving.RegelingZorgverzekering
