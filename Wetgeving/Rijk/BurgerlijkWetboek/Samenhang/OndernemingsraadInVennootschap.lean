import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvStructuur
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H04a.Advies

/-!
# Samenhang: de ondernemingsraad in Boek 2 van het Burgerlijk Wetboek en in de Wet op de ondernemingsraden

Art. 2:107a, 2:134a, 2:135 en 2:144a geven een ondernemingsraad een standpunt in de algemene vergadering. Of er een raad is en welke rechten hij daarnaast heeft, regelt de Wet op de ondernemingsraden.
-/

namespace Wetgeving.BurgerlijkWetboek

open WetOpDeOndernemingsraden (Onderneming Bestuurderaanvraag Bestuurderbesluit)

/-- "krachtens wettelijke bepalingen een ondernemingsraad heeft ingesteld": de raad is er werkelijk (`ingesteld`), en de Wet op de ondernemingsraden is op deze dag op hem van toepassing, op welke grond ook. De plicht om een raad in te stellen
is niet genoeg. -/
@[artikel "2:107a" 3, artikel "2:134a" 1, artikel "2:135" 2, artikel "2:144a" 1]
def Raadsstandpunt.vanOnderneming (o : Onderneming) (op : Dag) (ingesteld gelegenheid : Bool) (standpunt : Option Bool) : Raadsstandpunt :=
  { eigenRaad := ingesteld && (o.grond op).isSome, gelegenheidVoorOproeping := gelegenheid, standpuntMeegestuurd := standpunt }

/-- **Bij vijftig mensen moet de raad worden gehoord voordat de aandeelhouders een directeur ontslaan, bij 49 niet.** Een vrijwillige raad telt hier wel mee, terwijl hij een bedrijf niet structuurplichtig maakt (art. 2:153 lid 2 onder b). -/
theorem art2_134a_vijftig (d : Dag) : (Raadsstandpunt.vanOnderneming { personen := 50 } d true false none).magNaarVergadering = false ∧ (Raadsstandpunt.vanOnderneming { personen := 49 } d true false none).magNaarVergadering = true ∧
    (Raadsstandpunt.vanOnderneming { personen := 49, vrijwillig := some ⟨some d⟩ } d true false none).magNaarVergadering = false ∧
    Structuurstand.groot { vermogen := 100, raden := (Onderneming.grond { personen := 49, vrijwillig := some ⟨some d⟩ } d).toList, werknemersInNederland := 100 } 100 = false := by
  simp [Raadsstandpunt.vanOnderneming, Onderneming.grond, Onderneming.wettelijkVerplicht, WetOpDeOndernemingsraden.grensOndernemingsraad, WetOpDeOndernemingsraden.Ontheffingsstand.vrijOp, Raadsstandpunt.magNaarVergadering, Raadsstandpunt.teHoren, Structuurstand.groot]

/-- **Wie zijn plicht verzuimt en geen raad heeft, kan het voorstel toch aan de aandeelhouders voorleggen**: art. 2:107a lid 3 en 2:134a lid 1 gaan over een raad die er is, niet over een raad die er had moeten zijn. -/
theorem art2_107a_nooitIngesteld (n : Nat) (d : Dag) : (Raadsstandpunt.vanOnderneming { personen := n } d false false none).magNaarVergadering = true ∧
    (Raadsstandpunt.vanOnderneming { personen := 50 } d false false none).eigenRaad = false ∧ (Onderneming.grond { personen := 50 } d).isSome = true := by
  simp [Raadsstandpunt.vanOnderneming, Onderneming.grond, Onderneming.wettelijkVerplicht, WetOpDeOndernemingsraden.grensOndernemingsraad, WetOpDeOndernemingsraden.Ontheffingsstand.vrijOp, Raadsstandpunt.magNaarVergadering, Raadsstandpunt.teHoren]

/-- **De raad heeft twee kansen, en de ene vervangt de andere niet.** Wie hem alleen een standpunt voor de vergadering vroeg (art. 2:134a) zonder overleg, heeft nog geen advies gevraagd volgens art. 30 van de Wet op de ondernemingsraden; en een keurig
adviestraject zonder gelegenheid vóór de oproeping is voor Boek 2 te laat. -/
theorem art2_134a_en_art30 (b : Bestuurderbesluit) (d : Dag) : (Raadsstandpunt.vanOnderneming { personen := 80 } d true true none).magNaarVergadering = true ∧ (Bestuurderaanvraag.mk true true true 0).gelegenheid b = false ∧
    (Bestuurderaanvraag.mk true true true 1).gelegenheid b = true ∧ (Raadsstandpunt.vanOnderneming { personen := 80 } d true false none).magNaarVergadering = false := by
  cases b <;> simp [Raadsstandpunt.vanOnderneming, Onderneming.grond, Onderneming.wettelijkVerplicht, WetOpDeOndernemingsraden.grensOndernemingsraad, WetOpDeOndernemingsraden.Ontheffingsstand.vrijOp, Raadsstandpunt.magNaarVergadering, Raadsstandpunt.teHoren,
    Bestuurderaanvraag.gelegenheid]

end Wetgeving.BurgerlijkWetboek
