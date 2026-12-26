import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.Bezwaar
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Bevoegdheid
import Wetgeving.Rijk.Provinciewet.Samenhang.Rechtsbescherming
import Wetgeving.Rijk.Waterschapswet.H05.DagelijksBestuur
import Wetgeving.Rijk.Waterschapswet.H21.Vernietiging

/-!
# Naar welke rechter: de Awb en de Waterschapswet

Bijlage 1 bij de Awb noemt drie besluiten waartegen geen bezwaar nodig is (art. 31 lid 3, 33 lid 4 en 41 lid 5); bijlage 2 zegt welke naar de Afdeling bestuursrechtspraak gaan (art. 2) en waartegen geen beroep openstaat (art. 1).
-/

namespace Wetgeving.Waterschapswet

/-- Een besluit op grond van een onderdeel van deze wet dat bijlage 2 bij de Awb met een letter noemt. -/
def volgensOnderdeel (onderdeel : String) : Awb.Besluitgrondslag := ⟨"Waterschapswet", (·.onderdelen.contains onderdeel)⟩

/-- Einde van het lidmaatschap van een geborgd lid (art. 31 lid 3). -/
@[artikel "31" 3]
def eindeLidmaatschap : Awb.Besluitgrondslag := volgensOnderdeel "c. een besluit van het algemeen bestuur van een waterschap als bedoeld in artikel 31, derde lid"

/-- Vervallenverklaring van een geborgd lid (art. 33 lid 4). -/
@[artikel "33" 4]
def vervallenverklaring : Awb.Besluitgrondslag := volgensOnderdeel "d. een besluit van het algemeen bestuur van een waterschap als bedoeld in artikel 33, vierde lid"

/-- Vernietiging door gedeputeerde staten (art. 156 lid 1). -/
@[artikel "156" 1, artikel "162"]
def vernietigingsbesluit : Awb.Besluitgrondslag := volgensOnderdeel "f. artikel 156, eerste lid"

/-- **Wie zijn geborgde zetel verliest, kan bij de Afdeling bestuursrechtspraak terecht**, net als een waterschap waarvan een besluit is vernietigd. -/
theorem zetelverlies_afdeling : [eindeLidmaatschap, vervallenverklaring, vernietigingsbesluit].all (fun g => Awb.art8_6_bevoegd g == .afdelingBestuursrechtspraak && ({ grondslag := g } : Awb.BeroepenBesluit).vatbaar) = true := by decide +kernel

/-- Een besluit dat bijlage 1 bij de Awb van bezwaar uitzondert, zoals het ontslag van een dagelijks bestuurder (art. 41 lid 5). -/
@[artikel "31" 3, artikel "33" 4, artikel "41" 5]
def zonderBezwaar : Awb.Besluitgrondslag := ⟨"Waterschapswet", (·.omschrijving == "de artikelen 31, derde lid, 33, vierde lid, en 41, vijfde lid")⟩

/-- **Een dagelijks bestuurder die het vertrouwen verliest, kan naar de rechtbank; een gedeputeerde of wethouder kan nergens heen.** Bij de provincie sluit bijlage 2 het beroep uit (`Provinciewet.ontslag_geenBeroep`); voor art. 41 lid 5 staat dat er niet. Bezwaar
is niet nodig. -/
theorem ontslag_welBeroep : ({ grondslag := zonderBezwaar } : Awb.BeroepenBesluit).vatbaar = true ∧ ({ grondslag := Provinciewet.vertrouwensontslag } : Awb.BeroepenBesluit).vatbaar = false ∧ Awb.art8_6_bevoegd zonderBezwaar = .rechtbank ∧
    Awb.art7_1_eerstBezwaar { grondslag := zonderBezwaar } = false ∧ art41_lid5_magOntslaan true false = true := by decide +kernel

/-- De weigering van gedeputeerde staten om een besluit te vernietigen, of het uitblijven daarvan. -/
@[artikel "156" 1]
def geweigerdeVernietiging : Awb.Besluitgrondslag := ⟨"Waterschapswet", (·.omschrijving.startsWith "artikel 156, eerste lid, voor zover het betreft de weigering")⟩

/-- **Een burger kan de provincie niet via de rechter dwingen een waterschapsbesluit te vernietigen**; tegen een vernietiging zelf kan hij wel op. -/
theorem weigering_geenBeroep : ({ grondslag := geweigerdeVernietiging } : Awb.BeroepenBesluit).vatbaar = false ∧ Toezichtsbesluit.vernietiging.beroepMogelijk true { uitsluitingen := [.schorsingOfVernietiging], grondslag := vernietigingsbesluit } = true := by decide +kernel

end Wetgeving.Waterschapswet
