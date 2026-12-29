import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Beleidsregels
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.Toezicht
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H10.Mandaat
import Wetgeving.Rijk.Bekendmakingswet.H01.Kennisgeving
import Wetgeving.Rijk.WetOnafhankelijkeRisicobeoordelingNVWA.H02.Aanwijzingen
import Wetgeving.Rijk.WetOnafhankelijkeRisicobeoordelingNVWA.H02.Taken

/-!
# De onafhankelijke risicobeoordeling, de Algemene wet bestuursrecht en de Bekendmakingswet
-/

namespace Wetgeving.WetOnafhankelijkeRisicobeoordelingNVWA

/-- **Een risicobeoordelaar kan geen toezichthouder zijn op de terreinen van art. 3** (art. 5:11 Awb), hoe het toezicht ook is opgedragen. Hij heeft
daar dus ook geen bevoegdheid om bedrijven te betreden of monsters te vorderen. -/
theorem awb5_11_beoordelaarGeenToezichthouder (pakket : List (Werk × Beleidsterrein)) (h : art3_pakketToegestaan pakket = true)
    (x : Werk × Beleidsterrein) (hx : x ∈ pakket) (taak : art2_lid1_taak x.1 = true) (g : Option Awb.Toezichtgrondslag)
    (t : Beleidsterrein) (ht : t ≠ .andereMinister) :
    Awb.art5_11_toezichthouder g (fun t => pakket.contains (.toezicht, t)) t = false := by
  have hn : pakket.contains (Werk.toezicht, t) = false := by
    cases hc : pakket.contains (Werk.toezicht, t) with
    | false => rfl
    | true =>
      have := art3_scheiding pakket h x (.toezicht, t) hx (List.contains_iff_mem.1 hc) taak
      cases t <;> first | exact absurd rfl ht | exact absurd this (by decide)
  simp only [Awb.art5_11_toezichthouder, hn, Bool.false_and]

/-- **Art. 5 perkt de Awb in.** De directeur krijgt zijn taak van de wet en werkt onder de minister. Dan mag de minister hem volgens art. 10:22 Awb
ook voor één geval instrueren, en eist dat artikel geen vorm. Hier mag een mondelinge aanwijzing niet, en een schriftelijke zonder mededeling
evenmin. -/
theorem awb10_22_strengereVorm (besluit d : Bool) (m : Option Bekendmakingswet.Blad) :
    Awb.art10_22_instructieMogelijk true besluit = true ∧ (Aanwijzing.individueel false d m).inOrde = false ∧
      (Aanwijzing.individueel true d none).inOrde = false := by
  cases d <;> simp [Awb.art10_22_instructieMogelijk, Aanwijzing.inOrde]

/-- Beleidsregels over de taak van de directeur kan de minister al vaststellen op grond van art. 4:81 lid 1 Awb. Nieuw in art. 5 lid 1 is dat een
algemene aanwijzing niet anders kan. -/
theorem awb4_81_beleidsregels : Awb.art4_81_magBeleidsregelsStellen .onderVerantwoordelijkheid = true ∧
    (Aanwijzing.algemeen true).inOrde = true ∧ (Aanwijzing.algemeen false).inOrde = false := by decide

/-- **Elke aanwijzing is in de Staatscourant te vinden.** De algemene omdat beleidsregels van het Rijk daar worden bekendgemaakt, de individuele door
art. 5 lid 3; dat is ook het blad dat de Bekendmakingswet voor mededelingen van het Rijk aanwijst. -/
theorem bekendmakingswet_staatscourant (s d : Bool) (m : Option Bekendmakingswet.Blad)
    (h : (Aanwijzing.individueel s d m).inOrde = true) :
    m = Bekendmakingswet.art12_blad .rijk ∧ Bekendmakingswet.art4_5_6_voorgeschrevenBlad .rijk .beleidsregel = .staatscourant :=
  ⟨((Aanwijzing.nooitInStilte s d m).1 h).2.2, by decide⟩

end Wetgeving.WetOnafhankelijkeRisicobeoordelingNVWA
