import Basis.Kalender
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H03.Bedrijfshulpverlening

/-!
# Arbeidsomstandighedenwet, art. 12: met wie de werkgever overlegt, voor en na 1 juli 2026

Bron: BWBR0010346, toestand 1 juli 2026 en, voor de oude regel, toestand 20 juni 2023. Art. 12 en de verwijzingen daarnaar in 27 lid 5 en
33 lid 1. <https://wetten.overheid.nl/BWBR0010346/2026-07-01>

De wijziging (Stb. 2026, 18) heeft geen overgangsrecht. De oude regel staat hier om te laten zien wat er veranderde.
-/

namespace Wetgeving.Arbeidsomstandighedenwet

/-- De dag waarop het nieuwe art. 12 in werking trad. -/
def ingangRaadpleging : Datum := ⟨2026, 7, 1⟩

/-- Een onderneming, voor zover art. 12 onderscheid maakt. -/
@[artikel "12" 1]
structure Onderneming where
  /-- Er is een ondernemingsraad of personeelsvertegenwoordiging. -/
  medezeggenschap : Bool
  /-- "in de regel … werkzaam"; alleen de oude regel vraagt dit. -/
  werkzamePersonen : Nat
  deriving DecidableEq, Repr

/-- Wie wordt geraadpleegd. -/
@[artikel "12" 1]
inductive Overlegpartner where
  | medezeggenschapsorgaan
  | belanghebbendeWerknemers
  deriving DecidableEq, Repr

/-- Art. 12 lid 1: de ondernemingsraad of personeelsvertegenwoordiging, en als die ontbreekt de belanghebbende werknemers. -/
@[artikel "12" 1]
def Onderneming.raadpleegt (o : Onderneming) : Overlegpartner :=
  if o.medezeggenschap then .medezeggenschapsorgaan else .belanghebbendeWerknemers

/-- Art. 12 lid 2 en 3 zoals zij tot 1 juli 2026 luidden: zonder ondernemingsraad of personeelsvertegenwoordiging was overleg met de
werknemers alleen verplicht "in ondernemingen waarin in de regel minder dan 10 personen werkzaam zijn". -/
def Onderneming.overlegdeTot2026 (o : Onderneming) : Option Overlegpartner :=
  if o.medezeggenschap then some .medezeggenschapsorgaan
  else if o.werkzamePersonen < 10 then some .belanghebbendeWerknemers
  else none

/-- Met wie overleg verplicht is op een dag; `none`: geen verplicht overleg. -/
@[artikel "12" 1]
def Onderneming.verplichtOverleg (o : Onderneming) (op : Datum) : Option Overlegpartner :=
  if op.nr < ingangRaadpleging.nr then o.overlegdeTot2026 else some o.raadpleegt

/-- **Sinds 1 juli 2026 is er altijd iemand om mee te overleggen.** Het verschil met de oude regel zit precies bij ondernemingen
met tien of meer mensen zonder ondernemingsraad of personeelsvertegenwoordiging. -/
theorem raadpleging_verschil (o : Onderneming) :
    o.verplichtOverleg ⟨2026, 7, 1⟩ = some o.raadpleegt ∧
    (o.verplichtOverleg ⟨2026, 6, 30⟩ ≠ o.verplichtOverleg ⟨2026, 7, 1⟩ ↔ o.medezeggenschap = false ∧ 10 ≤ o.werkzamePersonen) := by
  have h1 : ¬ Datum.nr ⟨2026, 7, 1⟩ < ingangRaadpleging.nr := by decide
  have h2 : Datum.nr ⟨2026, 6, 30⟩ < ingangRaadpleging.nr := by decide
  refine ⟨by simp [Onderneming.verplichtOverleg, h1], ?_⟩
  simp only [Onderneming.verplichtOverleg, h1, h2, ite_true, ite_false, Onderneming.overlegdeTot2026, Onderneming.raadpleegt]
  cases o.medezeggenschap <;> simp

/-- De onderwerpen die "in ieder geval" worden besproken (art. 12 lid 2). -/
@[artikel "12" 2]
inductive Overlegonderwerp where
  /-- a: de aanwijzing van bedrijfshulpverleners (art. 15). -/
  | bedrijfshulpverleners
  /-- b: de risico-inventarisatie en -evaluatie (art. 5). -/
  | risicoInventarisatie
  /-- c: de deskundige bijstand van art. 13 lid 1–3. -/
  | deskundigeBijstand
  /-- d: de aanvullende bijstand van art. 14. -/
  | aanvullendeBijstand
  /-- e. -/
  | arbodienst
  /-- f: de voorlichting van art. 8. -/
  | voorlichting
  deriving DecidableEq, Repr

@[artikel "12" 2]
def Overlegonderwerp.alle : List Overlegonderwerp :=
  [.bedrijfshulpverleners, .risicoInventarisatie, .deskundigeBijstand, .aanvullendeBijstand, .arbodienst, .voorlichting]

/-- Er staat geen onderwerp te weinig in de lijst. -/
theorem Overlegonderwerp.volledig (o : Overlegonderwerp) : o ∈ alle := by cases o <;> decide

/-- Art. 12 lid 1 en 2: de werkgever heeft geraadpleegd. `metJuistePartner`: met wie lid 1 aanwijst; `overWezenlijkeMaatregelen`: alle
maatregelen "van wezenlijk belang" kwamen aan de orde (open norm). -/
@[artikel "12" 1, artikel "12" 2]
def art12_voldoet (metJuistePartner overWezenlijkeMaatregelen : Bool) (besproken : List Overlegonderwerp) : Bool :=
  metJuistePartner && overWezenlijkeMaatregelen && Overlegonderwerp.alle.all besproken.contains

/-- Art. 33 lid 1: het niet naleven van art. 12 lid 1 en 2 en van art. 15 lid 1 en 3 is een overtreding. De verwijzing naar art. 12 is van 1
juli 2026; daarvoor was gebrekkig overleg geen overtreding. -/
@[artikel "33" 1]
def art33_overtreding (op : Datum) (raadplegingVoldoet bhvVoldoet : Bool) : Bool :=
  (decide (ingangRaadpleging.nr ≤ op.nr) && !raadplegingVoldoet) || !bhvVoldoet

/-- **Bedrijfshulpverleners aanwijzen zonder daarover te overleggen is nu een overtreding**, ook als de hulpverlening zelf op orde is. Een
dag eerder was het dat nog niet. -/
theorem bhv_zonderOverleg (partner maatregelen : Bool) (besproken : List Overlegonderwerp)
    (h : besproken.contains .bedrijfshulpverleners = false) (werkzaam : List Werkverhouding) (bhv : List Bedrijfshulpverlener)
    (hb : art15_voldoet werkzaam bhv true = true) :
    art33_overtreding ⟨2026, 7, 1⟩ (art12_voldoet partner maatregelen besproken) (art15_voldoet werkzaam bhv true) = true ∧
    art33_overtreding ⟨2026, 6, 30⟩ (art12_voldoet partner maatregelen besproken) (art15_voldoet werkzaam bhv true) = false := by
  have hv : art12_voldoet partner maatregelen besproken = false := by
    simp only [art12_voldoet, Overlegonderwerp.alle, List.all_cons, h, Bool.false_and, Bool.and_false]
  rw [hv, hb]
  decide

vereist WetOpDeOndernemingsraden voor Onderneming omdat "wat een ondernemingsraad of personeelsvertegenwoordiging is"

end Wetgeving.Arbeidsomstandighedenwet
