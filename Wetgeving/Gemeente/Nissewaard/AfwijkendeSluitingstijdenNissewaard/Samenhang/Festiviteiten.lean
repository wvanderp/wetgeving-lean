import Wetgeving.Gemeente.Nissewaard.AfwijkendeSluitingstijdenNissewaard.H01.Aanwijzing
import Wetgeving.Gemeente.Nissewaard.CollectieveFestiviteitenNissewaard.H01.Vanaf2025

/-!
# Samenhang: hoe laat dicht en hoe lang luider in de Nieuwjaarsnacht

De burgemeester bepaalt tot hoe laat een café open mag zijn (APV 2:30), het college tot hoe laat het meer geluid mag maken (APV 4:2). Dat zijn
twee besluiten.
-/

namespace Wetgeving.AfwijkendeSluitingstijdenNissewaard

open CollectieveFestiviteitenNissewaard (Besluit)

/-- Tot welk uur de festiviteit in de Nieuwjaarsnacht duurt, volgens het besluit van het college voor dat jaar. -/
def festiviteitTotUur (jaar : Nat) : Option Nat :=
  (CollectieveFestiviteitenNissewaard.besluiten.find? (·.jaar == jaar)).bind fun b =>
    (b.tijdvakken.find? fun t => t.festiviteit == "Nieuwjaarsnacht" && t.datum == ⟨jaar, 1, 1⟩).map (·.totUur)

/-- **Bevinding.** In 2025 en 2026 mocht een café tot 04.00 uur open zijn, maar gold de ruimere geluidsnorm maar tot 02.00 uur. In 2024 liepen
de twee besluiten gelijk, en in 2027 doen zij dat weer. -/
theorem nieuwjaar_openEnGeluid :
    nieuwjaarsbesluiten.map (fun b => (b.jaar, b.geslotenVanafUur, festiviteitTotUur b.jaar)) =
      [(2024, 2, some 2), (2025, 4, some 2), (2026, 4, some 2), (2027, 4, some 4)] := by decide +kernel

end Wetgeving.AfwijkendeSluitingstijdenNissewaard
