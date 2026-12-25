import Wetgeving.Rijk.Vuurwerkbesluit.H02.Ontheffing
import Wetgeving.Rijk.WetMilieubeheer.H09.Vuurwerkverbod

/-!
# Samenhang: het Vuurwerkbesluit en het vuurwerkverbod van de Wet milieubeheer

De Wet milieubeheer (art. 9.2.2.1a) verbiedt F2 en F3 voor burgers. Het Vuurwerkbesluit verbiedt daarnaast professioneel en
niet ingedeeld vuurwerk (art. 1.2.2) en regelt de ontheffing. Samen bepalen zij wat iemand mag afsteken.
-/

namespace Wetgeving.Vuurwerkbesluit

open WetMilieubeheer

/-- Art. 9.2.2.1a lid 1 Wet milieubeheer, toegepast op dit artikel en deze gebruiker. -/
def wetVerbiedt (a : PyrotechnischArtikel) (g : Gebruiker) : Bool :=
  art9_2_2_1a_lid1_verboden a.categorie (art2_1_1_aangewezen a) g.gespecialiseerd.isSome g.ontheffing

/-- Het afsteken is verboden: door de wet, door art. 1.2.2 lid 3 of 3B.1 van het besluit, of omdat iemand met een ontheffing
buiten het tijdvak van art. 2.3.2a vuurwerk van F2 afsteekt. Of iemand zich ook gevaarlijk gedraagt (art. 1.2.7) staat hier
los van. -/
def afsteken_verboden (f : Afsteken) (l : Lezing3B_1 := .strekking) : Bool :=
  wetVerbiedt f.artikel f.gebruiker ||
    (art1_1_3_vanToepassing f.artikel f.uitzondering &&
      (art1_2_2_lid3_verboden f.artikel f.gebruiker || art3B_1_lid1_verboden f l ||
        (f.gebruiker.ontheffing && f.gebruiker.gespecialiseerd.isNone && f.artikel.categorie == .f2 &&
          !art2_3_2a_lid3_a_tijdvak f.moment)))

/-- **De hoofdregel voor burgers.** Van al het vuurwerk mag een burger alleen F1 afsteken, en dat op elk moment van het
jaar. -/
theorem burger_alleenF1 (a : PyrotechnischArtikel) (m : Moment) (h : art1_1_1_vuurwerk a = true) :
    afsteken_verboden { artikel := a, moment := m } = (a.categorie != .f1) := by
  have h3 := (art3B_1_burger a m h).2
  cases hc : a.categorie <;>
    simp [art1_1_1_vuurwerk, art1A_1_3_lid3_a_vuurwerk, hc] at h <;>
    simp [afsteken_verboden, wetVerbiedt, art9_2_2_1a_lid1_verboden, art9_2_2_1a_verbodenCategorie, h3,
      art1_2_2_lid3_verboden, art1_2_2_lid8_professioneel, art1_1_1_professioneelVuurwerk,
      art1A_1_3_lid3_b_theatergebruik, art1_1_3_vanToepassing, art1_1_1_vuurwerk, art1A_1_3_lid3_a_vuurwerk, hc, h]

/-- Wie een ontheffing heeft, mag aangewezen vuurwerk van F2 precies in het tijdvak van art. 2.3.2a afsteken. -/
theorem ontheffing_alleenTijdvak (a : PyrotechnischArtikel) (m : Moment) (hc : a.categorie = .f2)
    (ha : art2_1_1_aangewezen a = true) :
    afsteken_verboden { artikel := a, gebruiker := { ontheffing := true }, moment := m } =
      !art2_3_2a_lid3_a_tijdvak m := by
  simp [afsteken_verboden, wetVerbiedt, art9_2_2_1a_lid1_verboden, art9_2_2_1a_verbodenCategorie,
    art9_2_2_1a_lid4_ontheffingMogelijk, art1_2_2_lid3_verboden, art1_2_2_lid8_professioneel,
    art1_1_1_professioneelVuurwerk, art1A_1_3_lid3_b_theatergebruik, art3B_1_lid1_verboden, art3B_1_lid1_vanToepassing,
    art3B_1_lid1_uitgezonderd, art1_1_3_vanToepassing, art1_1_1_vuurwerk, art1A_1_3_lid3_a_vuurwerk, hc, ha]

/-- **Bevinding.** Sterretjes en Bengaalse fakkels van F2 zijn fop- en schertsvuurwerk. Het besluit laat die met rust
(art. 2.3.7), maar de wet verbiedt al het vuurwerk van F2. Een burger mag ze dus toch niet hebben. -/
theorem sterretjeF2_tochVerboden (a : PyrotechnischArtikel) (m : Moment) (w : Nat) (publiek : Bool)
    (hc : a.categorie = .f2) (hf : art2_1_1_aangewezenAlsFopEnScherts a = true) :
    art1_2_4_consumentVerboden a m w publiek false = false ∧ wetVerbiedt a {} = true := by
  simp [art1_2_4_consumentVerboden, art2_1_1_fopEnScherts a hf, wetVerbiedt, art9_2_2_1a_lid1_verboden,
    art9_2_2_1a_verbodenCategorie, hc]

/-- Het besluit is strenger dan de wet: elke verkoop in het tijdvak van art. 2.3.3 lid 2 valt op een dag van art. 9.2.2.1a lid 6
van de wet. Op 29 december laat de wet de verkoop aan een ontheffinghouder toe, het besluit nog niet. -/
theorem verkoop_besluitStrenger (m : Moment) (c : Categorie) (h : art2_3_3_lid2_tijdvak m = true) :
    art9_2_2_1a_lid2_verboden c false true m.maand m.dag = false ∧
    art9_2_2_1a_lid2_verboden c false true 12 29 = false ∧ art2_3_3_lid2_tijdvak { m with dag := 29 } = false := by
  simp only [art2_3_3_lid2_tijdvak, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hm, hd⟩, _⟩, _⟩ := h
  simp [art9_2_2_1a_lid2_verboden, art9_2_2_1a_lid6_dag, art2_3_3_lid2_tijdvak, hm, hd]

end Wetgeving.Vuurwerkbesluit
