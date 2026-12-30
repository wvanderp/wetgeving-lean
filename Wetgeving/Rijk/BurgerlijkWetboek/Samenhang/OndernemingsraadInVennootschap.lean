import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvStructuur
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H04a.Advies

/-!
# Samenhang: de ondernemingsraad in Boek 2 van het Burgerlijk Wetboek en in de Wet op de ondernemingsraden

Art. 2:107a, 2:134a, 2:135 en 2:144a geven een ondernemingsraad een standpunt in de algemene vergadering. Of er een raad is en welke rechten hij daarnaast heeft, regelt de Wet op de ondernemingsraden.
-/

namespace Wetgeving.BurgerlijkWetboek

open WetOpDeOndernemingsraden (Onderneming Bestuurderaanvraag Bestuurderbesluit)

/-- "krachtens wettelijke bepalingen een ondernemingsraad … ingesteld": de Wet op de ondernemingsraden is op deze dag op de raad van toepassing, op welke grond ook. -/
@[artikel "2:107a" 3, artikel "2:134a" 1, artikel "2:135" 2, artikel "2:144a" 1]
def Raadsstandpunt.vanOnderneming (o : Onderneming) (op : Dag) (gelegenheid : Bool) (standpunt : Option Bool) : Raadsstandpunt :=
  { eigenRaad := (o.grond op).isSome, gelegenheidVoorOproeping := gelegenheid, standpuntMeegestuurd := standpunt }

/-- **Bij vijftig mensen moet de raad worden gehoord voordat de aandeelhouders een directeur ontslaan, bij 49 niet.** Een vrijwillige raad telt hier wel mee, terwijl hij een bedrijf niet structuurplichtig maakt (art. 2:153 lid 2 onder b). -/
theorem art2_134a_vijftig (d : Dag) : (Raadsstandpunt.vanOnderneming { personen := 50 } d false none).magNaarVergadering = false ∧ (Raadsstandpunt.vanOnderneming { personen := 49 } d false none).magNaarVergadering = true ∧
    (Raadsstandpunt.vanOnderneming { personen := 49, vrijwillig := some ⟨some d⟩ } d false none).magNaarVergadering = false ∧
    Structuurstand.groot { vermogen := 100, raden := (Onderneming.grond { personen := 49, vrijwillig := some ⟨some d⟩ } d).toList, werknemersInNederland := 100 } 100 = false := by
  simp [Raadsstandpunt.vanOnderneming, Onderneming.grond, Onderneming.wettelijkVerplicht, WetOpDeOndernemingsraden.grensOndernemingsraad, WetOpDeOndernemingsraden.Ontheffingsstand.vrijOp, Raadsstandpunt.magNaarVergadering, Raadsstandpunt.teHoren, Structuurstand.groot]

/-- **De raad heeft twee kansen, en de ene vervangt de andere niet.** Wie hem alleen een standpunt voor de vergadering vroeg (art. 2:134a) zonder overleg, heeft nog geen advies gevraagd volgens art. 30 van de Wet op de ondernemingsraden; en een keurig
adviestraject zonder gelegenheid vóór de oproeping is voor Boek 2 te laat. -/
theorem art2_134a_en_art30 (b : Bestuurderbesluit) (d : Dag) : (Raadsstandpunt.vanOnderneming { personen := 80 } d true none).magNaarVergadering = true ∧ (Bestuurderaanvraag.mk true true true 0).gelegenheid b = false ∧
    (Bestuurderaanvraag.mk true true true 1).gelegenheid b = true ∧ (Raadsstandpunt.vanOnderneming { personen := 80 } d false none).magNaarVergadering = false := by
  cases b <;> simp [Raadsstandpunt.vanOnderneming, Onderneming.grond, Onderneming.wettelijkVerplicht, WetOpDeOndernemingsraden.grensOndernemingsraad, WetOpDeOndernemingsraden.Ontheffingsstand.vrijOp, Raadsstandpunt.magNaarVergadering, Raadsstandpunt.teHoren,
    Bestuurderaanvraag.gelegenheid]

end Wetgeving.BurgerlijkWetboek
