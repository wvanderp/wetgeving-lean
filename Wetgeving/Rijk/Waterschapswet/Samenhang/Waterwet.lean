import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.Waterschapswet.H18.Heffing
import Wetgeving.Rijk.Waterwet.H01.Begrippen
import Wetgeving.Rijk.Waterwet.H07.Dijkversterking
import Wetgeving.Rijk.Waterwet.H07.Verontreinigingsheffing

/-!
# De Waterschapswet naast de Waterwet: verontreinigingsheffing en dijkbijdrage

De Waterwet rekent zelf met art. 122g–122k van de Waterschapswet. Hier staat de andere kant: waar de Waterschapswet op de Waterwet steunt.
-/

namespace Wetgeving.Waterschapswet

/-- **De zesde belasting van een waterschap staat in de Waterwet.** Heeft het algemeen bestuur haar ingesteld (art. 7.2 lid 2 Waterwet), dan mag zij naast de vijf van art. 113 worden geheven; anders niet. -/
theorem art113_verontreinigingsheffing (ingesteld : Nat → Bool) (w : Nat) : art113_magHeffen none ((Waterwet.Bestemming.oppervlaktewater (.waterschap w)).heffer ingesteld).isSome = ingesteld w := by
  cases h : ingesteld w <;> simp [art113_magHeffen, Waterwet.Bestemming.heffer, h]

/-- **Een ambtenaar van het waterschap mag bij een lozer op de sloot alleen monsters nemen als er een verontreinigingsheffing is.** Is die niet ingesteld, dan mag hij daarvoor het terrein niet op. -/
theorem art128a_verontreinigingsheffing (ingesteld : Nat → Bool) (w : Nat) (n : Bool) (c : Controlehandeling) : c.mag ((Waterwet.Bestemming.oppervlaktewater (.waterschap w)).heffer ingesteld).isSome n = (ingesteld w && n && c != .betreden true) := by
  cases h : ingesteld w <;> simp [Controlehandeling.mag, Waterwet.Bestemming.heffer, h]

/-- **Een bedrijf dat water inneemt, telt op de sloot voor evenveel eenheden als op het riool**, met dezelfde tabel en hetzelfde overgangsrecht (art. 7.5 lid 6 Waterwet). -/
theorem art122k_verontreinigingsheffing (w : Waterinname) (b : Overgangsbedrijf) (jaar : Nat) (dag : Dag) : (Waterwet.Bepaling.ingenomenWater w).eenheden jaar = w.eenheden ∧ Waterwet.art7_5_lid6_oudRecht b dag = b.oudRecht dag := ⟨rfl, rfl⟩

/-- **De dijkbijdrage aan het Rijk komt uit de watersysteemheffing, niet uit de zuiveringsheffing.** Een waterschap met een tiende van de inwoners en van de waarde van gebouwen betaalt acht miljoen als het Rijk honderd miljoen voor gewone dijkversterkingen stort (art. 7.24 lid 2 Waterwet). -/
theorem art117_dijkbijdrage : BestedingWatersysteem.bijdrageHoogwaterbescherming.mag = true ∧ BestedingZuivering.ander.mag = false ∧ (Waterwet.Rijksstorting.mk 0 100000000).bijdrage ⟨1800000, 300000000000⟩ 18000000 3000000000000 = 8000000 := by decide +kernel

/-- **De retributie voor glastuinders verwijst naar een vervallen artikel.** Art. 3.4 Waterwet is op 1 januari 2024 opgegaan in art. 2.17 Omgevingswet. Elders in deze wet is die verwijzing wel vervangen (art. 1 en 122c). -/
@[verkeerdeVerwijzing in "115" lid 1 onder "d", staat Waterwet "3.4", bedoeld onbekend]
theorem art115_vervallenWaterwet : art115_afvalwaterVolgens.1 = "Waterwet" ∧ Waterwet.geldendeArtikelen.contains art115_afvalwaterVolgens.2 = false ∧ Taak.zuivering.volgensOmgevingswet = some .zuivering := by decide

end Wetgeving.Waterschapswet
