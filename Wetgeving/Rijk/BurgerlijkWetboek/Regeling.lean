import Basis.Regeling
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Adoptie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Afstamming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.BeedigdeVerklaring
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Beschermingsbewind
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Beschermingsmaatregelen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.BurgerlijkeStand
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Curatele
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.CurateleEnGezag
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Echtscheiding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.GeboorteEnOverlijden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Gemeenschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.GeregistreerdPartnerschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.HuwelijkVereisten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.HuwelijkVoltrekking
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.HuwelijkseVoorwaarden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Kinderbescherming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.LatereVermeldingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Levensonderhoud
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Mentorschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Minderjarigen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Minderjarigheid
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Naam
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Naamgebruik
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Nietigverklaring
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Omgang
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.OuderlijkGezag
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.RechtenEchtgenoten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Vermissing
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Verwantschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Voogdij
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.VoogdijBewind
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Woonplaats
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Administratie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Rechtspersonen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtsvorderingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Zaken
import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.Rechten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OnrechtmatigeDaad
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.HuurEnPacht

/-! # Burgerlijk Wetboek -/

namespace Wetgeving.BurgerlijkWetboek

def regeling : Regelingsgegevens where
  naam := "Burgerlijk Wetboek"
  soort := .wet
  id := some "BWBR0005288"
  overigeIds := ["BWBR0002656", "BWBR0003045", "BWBR0005291", "BWBR0005289", "BWBR0005290", "BWBR0006000", "BWBR0030068"]
  toestand := some "2024-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0005288/2024-02-09"

end Wetgeving.BurgerlijkWetboek
