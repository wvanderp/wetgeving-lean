import Basis.Verwijzing
import Basis.Kalender

/-!
# Vreemdelingenwet 2000, art. 71b en 71c: niet tijdig beslissen, zoals de wet luidt sinds 2025 en 2026

**Dit is recht van ná de peildatum.** Op 9 februari 2024 bestonden deze artikelen niet. Zij staan apart, met de versie
als invoer, zodat uitspraken uit 2026 aan het recht van hun eigen datum kunnen worden getoetst.

Bron: BWBR0011823, toestanden 28 februari 2026 en 16 oktober 2026 (gelijk in die van 17 december 2026).
<https://wetten.overheid.nl/BWBR0011823/2026-10-16>. Art. 71b: Stb. 2025, 96 (15 april 2025) en Stb. 2026, 315, art. IA
(16 oktober 2026). Art. 71c: Stb. 2026, 315, art. IA. Het overgangsrecht staat in art. IB van Stb. 2026, 315 en art. IX van
Stb. 2026, 127.
-/

namespace Wetgeving.Vreemdelingenwet2000

/-- De versies van art. 71b. -/
@[artikel "71b"]
inductive Versie71b where
  | april2025
  | oktober2026
  deriving DecidableEq, Repr

/-- Regels uit de Awb over niet tijdig beslissen. -/
inductive Awbregel where
  /-- Paragraaf 4.1.3.2: de bestuurlijke dwangsom. -/
  | par4_1_3_2
  /-- Art. 6:2 onder b: het niet tijdig beslissen staat gelijk met een besluit, zodat beroep openstaat. -/
  | art6_2_b
  /-- Art. 8:55c: de rechter stelt de bestuurlijke dwangsom vast. -/
  | art8_55c
  /-- Art. 8:55d: opdracht om binnen twee weken te beslissen, met een nadere dwangsom. -/
  | art8_55d
  /-- Art. 8:55f: beroep tegen niet tijdig bekendmaken van een beschikking van rechtswege. -/
  | art8_55f
  /-- Art. 8:72 lid 6: de dwangsom die de rechter kan opleggen als het bestuursorgaan een uitspraak niet naleeft. -/
  | art8_72_lid6
  deriving DecidableEq, Repr

/-- Art. 71b: "niet van toepassing op besluiten ten aanzien van aanvragen op grond van deze wet en beslissingen op bezwaar
tegen deze besluiten". In oktober 2026 zijn art. 8:55d en 8:72 lid 6 toegevoegd. -/
@[artikel "71b"]
def art71b_uitgesloten : Versie71b → Awbregel → Bool
  | _, .par4_1_3_2 | _, .art8_55c | _, .art8_55f => true
  | .oktober2026, .art8_55d | .oktober2026, .art8_72_lid6 => true
  | _, _ => false

/-- Een dwangsom die de rechter aan zijn uitspraak verbindt, kan alleen op art. 8:55d of 8:72 lid 6 Awb steunen. -/
@[artikel "71b"]
def rechterlijkeDwangsomMogelijk (v : Versie71b) : Bool :=
  !(art71b_uitgesloten v .art8_55d && art71b_uitgesloten v .art8_72_lid6)

/-- De wijziging van oktober 2026 schaft de rechterlijke dwangsom af. Beroep blijft open. -/
theorem art71b_verschil :
    rechterlijkeDwangsomMogelijk .april2025 = true ∧ rechterlijkeDwangsomMogelijk .oktober2026 = false ∧
    ∀ v, art71b_uitgesloten v .art6_2_b = false := by
  refine ⟨rfl, rfl, fun v => ?_⟩; cases v <;> rfl

/-- Art. 71c: stelt de rechter vast dat niet tijdig is beslist, dan "draagt hij … Onze Minister op dit binnen een door hem te
stellen redelijke termijn alsnog te doen". De opdracht is een plicht; wat redelijk is, is een oordeel. -/
@[artikel "71c"]
def art71c_opdracht (nietTijdigVastgesteld : Bool) (redelijkeTermijn : Nat) : Option Nat :=
  if nietTijdigVastgesteld then some redelijkeTermijn else none

/-! ## Overgangsrecht -/

/-- De dag waarop art. 71b (nieuw) en 71c in werking traden. -/
def inwerkingOktober2026 : Datum := ⟨2026, 10, 16⟩

/-- Stb. 2026, 315, art. IB: was vóór 16 oktober 2026 de beslistermijn verstreken en ook beroep ingesteld, dan blijft voor
dat beroep het oude art. 71b gelden en blijft art. 71c buiten toepassing. -/
def stb2026_315_artIB_versie (uitersteBeslisdag beroep : Dag) : Versie71b :=
  if uitersteBeslisdag < inwerkingOktober2026.nr ∧ beroep < inwerkingOktober2026.nr then .april2025 else .oktober2026

/-- Een beroep van op of na 16 oktober 2026 valt altijd onder het nieuwe recht, hoe lang de termijn ook al is
verstreken. -/
theorem stb2026_315_artIB_laterBeroep (u b : Dag) (h : inwerkingOktober2026.nr ≤ b) :
    stb2026_315_artIB_versie u b = .oktober2026 := by
  unfold stb2026_315_artIB_versie
  exact ite_eq_right fun ⟨_, hb⟩ => absurd hb (Nat.not_lt.2 h)

/-- Stb. 2026, 127, art. IX lid 6 onder c: op een asielaanvraag "ingediend voor 12 juni 2026" blijven de oude voorschriften
over "beslistermijnen" van toepassing, dus art. 42 en 43 (oud). -/
def stb2026_127_artIX_lid6_oudeBeslistermijn (ingediend : Dag) : Bool := decide (ingediend < Datum.nr ⟨2026, 6, 12⟩)

/-- Stb. 2026, 127, art. IX lid 1: de oude voornemenprocedure blijft alleen gelden voor lopende aanvragen "waarin reeds een
voornemen is uitgebracht". -/
def stb2026_127_artIX_lid1_oudeVoornemenprocedure (voornemenVoor12juni2026 : Bool) : Bool := voornemenVoor12juni2026

end Wetgeving.Vreemdelingenwet2000
