import Wetgeving.Rijk.RegelingAanwijzingConsumentenvuurwerk.H01.Overgang2026
import Wetgeving.Rijk.Vuurwerkbesluit.Samenhang.Vuurwerkverbod

/-!
# Samenhang: het verbod op fluit- en whirllading en het Vuurwerkbesluit

Sinds 28 december 2026 wijst de Regeling aanwijzing consumentenvuurwerk batterijen, kaarsen, buizen en mijnen met een fluit- of whirllading
niet meer aan. Volgens art. 1.1.1 van het besluit wordt zulk F2-vuurwerk dan professioneel vuurwerk. Tot 1 februari 2027 geldt
overgangsrecht voor ontheffinghouders en sommige vergunninghouders (Stcrt. 2026, 43576, art. II).

De regels van het besluit rekenen met de blijvende aanwijzing. `metOvergang` geeft het artikel zoals het op een dag en voor een bestemming
moet worden beoordeeld; daarna gelden de gewone regels van het besluit.
-/

namespace Wetgeving.Vuurwerkbesluit

open RegelingAanwijzingConsumentenvuurwerk

/-- Het artikel, beoordeeld op dag `d` voor deze bestemming: is het dan (nog) aangewezen, dan tellen de later verboden ladingen niet mee. -/
def PyrotechnischArtikel.metOvergang (a : PyrotechnischArtikel) (b : Bestemming) (d : Dag) : PyrotechnischArtikel :=
  { a with samenstelling := a.samenstelling.map fun v =>
      if aangewezenOp v b d then { v with samenstel := v.samenstel.zonderVerbodenLading } else v }

/-- Een batterij van F2 met een fluitlading. -/
def fluitartikel : PyrotechnischArtikel where
  categorie := .f2
  samenstelling := some fluitbatterij

/-- **Dezelfde batterij is nu professioneel vuurwerk.** Een vergunninghouder kan niet meer volstaan met een melding, hoe licht de partij ook
is, en de burgemeester kan voor een partij met zo'n batterij geen ontheffing meer verlenen. -/
theorem fluitartikel_professioneel (kg : Nat) (o : Ontheffingsaanvraag) (h : fluitartikel ∈ o.artikelen) :
    art1_1_1_professioneelVuurwerk fluitartikel = true ∧ art3B_4_lid1_meldingVolstaat fluitartikel kg = false ∧
      art2_3_2_kanVerlenen o = false := by
  have ha : art2_1_1_aangewezen fluitartikel = false := by decide
  refine ⟨by decide, by simp [art3B_4_lid1_meldingVolstaat, art1_1_1_consumentenvuurwerk, ha, show fluitartikel.categorie = .f2 from rfl,
    art1A_1_3_lid3_b_theatergebruik], ?_⟩
  have hn : (o.artikelen.all fun x => x.categorie == .f2 && art2_1_1_aangewezen x) = false := by
    rw [Bool.eq_false_iff]
    intro hall
    have := List.all_eq_true.mp hall _ h
    simp [ha] at this
  simp [art2_3_2_kanVerlenen, hn]

/-- **Met oud en nieuw 2026-2027 mag een ontheffinghouder haar nog afsteken**, in het gewone tijdvak van art. 2.3.2a. Een jaar later mag dat
op geen enkel moment meer. -/
theorem fluitartikel_jaarwisseling (m : Moment) :
    let f (dag : Datum) : Afsteken := { artikel := fluitartikel.metOvergang .ontheffinghouderJaarwisseling dag.nr, gebruiker := { ontheffing := true }, moment := m }
    afsteken_verboden (f ⟨2026, 12, 31⟩) = !art2_3_2a_lid3_a_tijdvak m ∧ afsteken_verboden (f ⟨2027, 1, 1⟩) = !art2_3_2a_lid3_a_tijdvak m ∧
      afsteken_verboden (f ⟨2027, 12, 31⟩) = true := by
  have h1 : art2_1_1_aangewezen (fluitartikel.metOvergang .ontheffinghouderJaarwisseling (Datum.nr ⟨2026, 12, 31⟩)) = true := by decide +kernel
  have h2 : art2_1_1_aangewezen (fluitartikel.metOvergang .ontheffinghouderJaarwisseling (Datum.nr ⟨2027, 1, 1⟩)) = true := by decide +kernel
  have h3 : art1_2_2_lid3_verboden (fluitartikel.metOvergang .ontheffinghouderJaarwisseling (Datum.nr ⟨2027, 12, 31⟩)) { ontheffing := true } = true := by
    decide +kernel
  refine ⟨ontheffing_alleenTijdvak _ m rfl h1, ontheffing_alleenTijdvak _ m rfl h2, ?_⟩
  simp only [afsteken_verboden, h3]
  simp [art1_1_3_vanToepassing, art1_1_1_vuurwerk, art1A_1_3_lid3_a_vuurwerk, PyrotechnischArtikel.metOvergang, fluitartikel]

end Wetgeving.Vuurwerkbesluit
