import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Jaarrekening
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Overeenkomsten
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H04b.Gegevens

/-!
# De Wet op de ondernemingsraden en het Burgerlijk Wetboek: jaarstukken, grootte en uitzendkrachten

Art. 31a en 31e verwijzen naar titel 9 van Boek 2, art. 1 lid 3 naar de uitzendovereenkomst van art. 7:690.
-/

namespace Wetgeving.WetOpDeOndernemingsraden

open BurgerlijkWetboek (Ondernemingsfeiten Grootte Herstelplicht OverigGegeven Controleverklaring Contract Terbeschikkingstelling art2_3_rechtspersoon art2_360_titel9
  art2_362_lid6_plichten art2_405_geconsolideerd art7_610_arbeidsovereenkomst art7_690_uitzendovereenkomst rechtspersoonGrootte)

/-! ## Rechtsvorm en jaarrekening -/

/-- De rechtsvorm van een ondernemer uit de particuliere sector, met voor stichting en vereniging de toets van art. 2:360 lid 3 BW. -/
@[artikel "31a" 2]
def Rechtsvorm.vanBW (f : Ondernemingsfeiten) : BurgerlijkWetboek.Rechtsvorm → Rechtsvorm
  | .vereniging => .vereniging (art2_360_titel9 f .vereniging)
  | .stichting => .stichting (art2_360_titel9 f .stichting)
  | .cooperatie => .cooperatie
  | .onderlingeWaarborgmaatschappij => .onderlingeWaarborgmaatschappij
  | .naamlozeVennootschap => .naamlozeVennootschap
  | .beslotenVennootschap => .beslotenVennootschap
  | .personenvennootschap => .personenvennootschap
  | .natuurlijkPersoon => .natuurlijkePersoon

/-- **De ondernemingsraad krijgt een jaarrekening precies als titel 9 van Boek 2 er een voorschrijft**, en beide wetten noemen dezelfde ondernemers rechtspersoon. -/
theorem art31a_volgtTitel9 (f : Ondernemingsfeiten) (r : BurgerlijkWetboek.Rechtsvorm) : (Rechtsvorm.vanBW f r).metJaarrekening = art2_360_titel9 f r ∧
    (Rechtsvorm.vanBW f r).rechtspersoon = art2_3_rechtspersoon r := by cases r <;> simp [Rechtsvorm.vanBW, Rechtsvorm.metJaarrekening, Rechtsvorm.rechtspersoon, art2_360_titel9, art2_3_rechtspersoon]

/-- **Een kleine bv geeft haar raad wel de jaarrekening, maar er hoort niets bij**: art. 2:396 lid 7 BW schrapt de overige gegevens van art. 2:392. -/
theorem art31a_kleineBv (o : OverigGegeven) : Jaarstuk.jaarrekening.verschuldigd { rechtsvorm := .beslotenVennootschap } = true ∧
    o.verplicht .beslotenVennootschap .klein = false ∧ o.verplicht .beslotenVennootschap .groot = true := by cases o <;> decide

/-- **Laat het concern een maatschappij uit de cijfers, dan krijgt de raad daar iets anders voor.** Er is dan geen geconsolideerde jaarrekening volgens art. 2:405 BW, maar wel recht
op gegevens over het gezamenlijke resultaat. -/
theorem art31a_lid3_onvolledig (r : Rechtsvorm) (groep opgenomen : List Nat) (n : Nat) (hn : n ∈ groep) (ho : opgenomen.contains n = false) :
    let j : Jaarcijfers := { rechtsvorm := r, groep := some (art2_405_geconsolideerd true groep opgenomen) }
    Jaarstuk.geconsolideerd.verschuldigd j = false ∧ Jaarstuk.groepsresultaat.verschuldigd j = true := by
  simp [Jaarstuk.verschuldigd, (BurgerlijkWetboek.art2_405_volledig groep opgenomen n hn ho).1]

/-- Art. 31a lid 2, slot: schiet de jaarrekening ernstig tekort, dan krijgt de raad de mededeling van art. 2:362 lid 6 BW tegelijk met de algemene vergadering. Gelezen als het
bericht uit de tweede zin van dat lid; de "laatste volzin" waarnaar art. 31a verwijst, gaat nu over beursfondsen. -/
@[artikel "31a" 2]
def art31a_lid2_mededeling (j : Jaarcijfers) (plichten : List Herstelplicht) : Bool :=
  Jaarstuk.jaarrekening.verschuldigd j && plichten.contains .berichtLedenOfAandeelhouders

/-- **De raad hoort van een ernstige fout in de cijfers, ook als een beursfonds die alleen aan de AFM meldt.** -/
theorem art31a_lid2_ernstigeFout (j : Jaarcijfers) (h : Jaarstuk.jaarrekening.verschuldigd j = true) (o a : Bool) :
    art31a_lid2_mededeling j (art2_362_lid6_plichten true o a) = true ∧ art31a_lid2_mededeling j (art2_362_lid6_plichten false o a) = false := by
  cases o <;> cases a <;> simp [art31a_lid2_mededeling, h, art2_362_lid6_plichten]

/-! ## De accountant (art. 31a lid 8) -/

/-- De verklaring van art. 2:393 lid 5 en 6 BW, zoals art. 31a lid 8 haar gebruikt. -/
@[artikel "31a" 8]
def Accountantsverklaring.vanBW (v : Controleverklaring) : Accountantsverklaring := ⟨v.oordeel == .afkeurend, v.onzekerVoortbestaan⟩

/-- **Een goedgekeurde jaarrekening kan toch rechtstreeks naar de raad gaan**: als de accountant twijfelt of het bedrijf blijft bestaan (art. 2:393 lid 5 onder h BW). Een afgekeurde
zonder die twijfel gaat er volgens de letter niet heen. -/
theorem art31a_lid8_goedgekeurd (v : Controleverklaring) :
    (v.oordeel = .goedkeurend → v.onzekerVoortbestaan = true → art31a_lid8_naarRaad (.vanBW v) = true ∧ art31a_lid8_naarRaad (.vanBW v) .woord = false) ∧
    (v.oordeel = .afkeurend → v.onzekerVoortbestaan = false → art31a_lid8_naarRaad (.vanBW v) = false) := by
  refine ⟨fun h g => ?_, fun h g => ?_⟩ <;> simp [art31a_lid8_naarRaad, Accountantsverklaring.vanBW, h, g]

/-! ## Klein, middelgroot of groot (art. 31e) -/

/-- De ondernemer voor art. 31d en 31e, met de grootte die titel 9 van Boek 2 BW hem geeft. -/
@[artikel "31e"]
def Beloningsplichtige.vanBW (personen : Nat) (f : Ondernemingsfeiten) (r : BurgerlijkWetboek.Rechtsvorm) (openbaarBelang : Bool) (jaren : List BurgerlijkWetboek.Jaarcijfers) :
    Beloningsplichtige :=
  { personen, rechtsvorm := .vanBW f r, kleinOfMiddelgroot := rechtspersoonGrootte openbaarBelang jaren != .groot }

/-- **Een middelgrote bv met driehonderd mensen houdt de beloningen van de top voor zich.** Pas na twee jaar boven de grenzen van art. 2:397 BW moet zij erover praten. Een beursfonds
moet het meteen. -/
theorem art31e_groei : let middel : BurgerlijkWetboek.Jaarcijfers := ⟨20000000, 40000000, 300⟩; let groot : BurgerlijkWetboek.Jaarcijfers := ⟨26000000, 55000000, 300⟩
    (Beloningsplichtige.vanBW 300 {} .beslotenVennootschap false [middel, groot]).plicht = false ∧
    (Beloningsplichtige.vanBW 300 {} .beslotenVennootschap false [middel, groot, groot]).plicht = true ∧
    (Beloningsplichtige.vanBW 300 {} .naamlozeVennootschap true [middel, middel]).plicht = true := by decide

/-! ## Uitzendkrachten (art. 1 lid 3) -/

/-- **Een uitzendkracht telt eerst alleen bij het uitzendbureau.** Hij heeft daar een gewone arbeidsovereenkomst. Bij de inlener telt hij na vijftien maanden. -/
theorem uitzendovereenkomst_telt (c : Contract) (t : Terbeschikkingstelling) (h : art7_690_uitzendovereenkomst c t = true) (bureau inlener m : Nat) :
    art7_610_arbeidsovereenkomst c = true ∧ (Werkende.mk (.inDienst true) ⟨false, false⟩ [bureau] bureau).teltIn bureau = true ∧
    ((Werkende.mk (.uitzendkracht m) ⟨false, false⟩ [inlener] inlener).teltIn inlener = true ↔ 15 ≤ m) :=
  ⟨(BurgerlijkWetboek.art7_690_werknemer c t h).1, uitgeleend_teltDubbel m bureau inlener⟩

end Wetgeving.WetOpDeOndernemingsraden
