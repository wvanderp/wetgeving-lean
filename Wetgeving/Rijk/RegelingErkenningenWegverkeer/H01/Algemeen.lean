import Basis.Tijd
import Wetgeving.Rijk.BesluitErkenningenWegverkeer.H01.Erkenningen

/-!
# Regeling erkenningen wegverkeer: wie een aanvraag kan doen, de verklaring omtrent het gedrag en de keurmeester

Bron: BWBR0051669, toestand 1 januari 2026, art. 2, 3 en 68 lid 1. <https://wetten.overheid.nl/BWBR0051669/2026-01-01>
-/

namespace Wetgeving.RegelingErkenningenWegverkeer

open BesluitErkenningenWegverkeer (Erkenning)
open Wegenverkeerswet1994 (Erkenningen Basisaanvraag)

/-- Art. 2, met art. 4aub lid 2 van de wet: een buitenlands bedrijf hoeft niet in het handelsregister te staan als het alleen
erkend wil worden als foliefabrikant, als lamineerder of voor wijzigingen aan voertuigen. Het overlegt dan een gelijkwaardig
document uit het eigen land. -/
@[artikel "2"]
def art2_geenHandelsregister (inNederlandGevestigd gelijkwaardigDocument : Bool) (gevraagd : List Erkenning) : Bool :=
  !inNederlandGevestigd && gelijkwaardigDocument && !gevraagd.isEmpty &&
    gevraagd.all [Erkenning.foliefabrikant, .lamineerder, .wijzigingGoedkeuring].contains

/-- Een buitenlandse garage die apk's wil doen, moet zich in Nederland inschrijven: zonder nummer in het handelsregister voldoet haar
aanvraag niet, hoe goed de rest ook is. -/
theorem art2_buitenlandseGarage {Adres : Type} (a : Basisaanvraag) (d : Bool) (l : List Erkenning)
    (r : List (Handelsregisterwet2007.Inschrijving Adres)) (op : Dag) (hl : Erkenning.apk ∈ l)
    (hv : a.vrijgesteldVanInschrijving = art2_geenHandelsregister false d l) (hn : a.inschrijfnummer = none) :
    a.voldoet r op = false := by
  have : art2_geenHandelsregister false d l = false := by
    have : l.all [Erkenning.foliefabrikant, .lamineerder, .wijzigingGoedkeuring].contains = false := by
      rw [List.all_eq_false]; exact ⟨_, hl, by decide⟩
    simp only [art2_geenHandelsregister, this, Bool.and_false]
  simp [Basisaanvraag.voldoet, hv, hn, this]

/-- Art. 3: wat aanleiding geeft om tussentijds een nieuwe verklaring te vragen. -/
@[artikel "3"]
inductive Aanleiding where
  /-- a. -/
  | veroordeling
  /-- b. -/
  | nieuweBestuurder
  /-- c: berichten die strafbare feiten in verband met de erkenning doen vermoeden. -/
  | vermoeden
  deriving DecidableEq, Repr

/-- Art. 3 met art. 4auc lid 2 van de wet: de laatste dag voor de nieuwe verklaring, zes weken na het verzoek van de RDW. Zonder
aanleiding of zonder verzoek is er geen termijn. -/
@[artikel "3"]
def art3_uiterlijk (aanleiding : Option Aanleiding) (verzoek : Option Dag) : Option Dag :=
  if aanleiding.isSome then verzoek.map (· + weken 6) else none

/-- **Een nieuwe bestuurder alleen is niet genoeg.** Art. 4auc lid 2 van de wet legt de plicht op zodra er een nieuw lid in het
bestuur komt. De regeling wacht op een verzoek van de RDW. Zie BEVINDINGEN.md. -/
theorem art3_wachtOpVerzoek (d : Dag) :
    art3_uiterlijk (some .nieuweBestuurder) none = none ∧ art3_uiterlijk (some .nieuweBestuurder) (some d) = some (d + 42) := by
  constructor <;> rfl

/-- Art. 68 lid 1, met art. 14 lid 5 van het besluit en art. 4aue van de wet: alleen een apk-keurmeester keurt, en dat bij een bedrijf
dat het rapport mag afgeven. -/
@[artikel "68" 1]
def art68_lid1_geldigeKeuring (e : Erkenningen Erkenning) (basisGeschorst : Bool) (geschorst : Erkenning → Bool)
    (vanToepassing bus keurmeester : Bool) : Bool :=
  BesluitErkenningenWegverkeer.art14_magRapportAfgeven e basisGeschorst geschorst vanToepassing bus &&
    Wegenverkeerswet1994.art4aue_magUitvoeren Erkenning.apk.terrein true keurmeester

/-- Voor een geldige apk zijn het bedrijf én de keurmeester nodig. -/
theorem art68_beideNodig (e : Erkenningen Erkenning) (g : Erkenning → Bool) (b v bus k : Bool)
    (h : art68_lid1_geldigeKeuring e b g v bus k = true) : e.specifiek.contains .apk = true ∧ k = true ∧ bus = false := by
  cases k <;> simp_all [art68_lid1_geldigeKeuring, BesluitErkenningenWegverkeer.art14_magRapportAfgeven, Erkenningen.magNu,
    Wegenverkeerswet1994.art4aue_magUitvoeren, Erkenning.terrein]

end Wetgeving.RegelingErkenningenWegverkeer
