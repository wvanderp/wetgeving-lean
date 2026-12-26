import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.Bezwaar
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Bevoegdheid
import Wetgeving.Rijk.Provinciewet.H03.Gedeputeerden
import Wetgeving.Rijk.Provinciewet.H08.Indeplaatsstelling
import Wetgeving.Rijk.Provinciewet.H10.GedeputeerdeStaten

/-!
# Naar welke rechter: de Awb en de Provinciewet

De bijlagen bij de Awb noemen de Provinciewet drie keer: zonder bezwaar (bijlage 1), bij de Afdeling bestuursrechtspraak (bijlage 2, art. 2) en zonder beroep (bijlage 2, art. 1).
-/

namespace Wetgeving.Provinciewet

/-- Een besluit op grond van deze wet, zoals een bijlage bij de Awb het omschrijft. De naam is de citeertitel van art. 297. -/
def volgensBijlage (onderdeel : String) : Awb.Besluitgrondslag := ⟨art297_citeertitel, (·.onderdelen.contains onderdeel)⟩

/-- Het ontslag van een gedeputeerde die het vertrouwen verloor (bijlage 2, art. 1 onder a). -/
@[artikel "49"]
def vertrouwensontslag : Awb.Besluitgrondslag := volgensBijlage "a. artikel 49"

/-- De weigering om een vraag van een statenlid te beantwoorden (bijlage 2, art. 1 onder d). -/
@[artikel "167" 3, artikel "179" 3]
def geweigerdeInlichtingen : Awb.Besluitgrondslag := volgensBijlage "d. de artikelen 167, derde lid, en 179, derde lid"

/-- **Een gedeputeerde die het vertrouwen verliest, kan nergens in beroep.** Art. 50 verbiedt de rechter de redenen te beoordelen; bijlage 2 bij de Awb sluit het beroep bij de bestuursrechter helemaal uit. Ook een statenlid dat geen antwoord
krijgt, kan niet naar de rechter: dat is een zaak voor provinciale staten zelf. -/
theorem ontslag_geenBeroep : ({ grondslag := vertrouwensontslag } : Awb.BeroepenBesluit).vatbaar = false ∧ ({ grondslag := geweigerdeInlichtingen } : Awb.BeroepenBesluit).vatbaar = false ∧ art50_rechterToetst .gronden = false ∧
    statenMoetenOntslaan .vertrouwenOpgezegd = false ∧ moetVerstrekken true .doorLeden = false := by decide +kernel

/-- Wie beroep instelt tegen een indeplaatsstelling (art. 121), zoals de bijlagen bij de Awb het onderscheiden. -/
@[artikel "121" 1]
def indeplaatsstellingBeroep (door : Orgaan) : List String :=
  match door with
  | .gedeputeerdeStaten | .commissaris => ["b. artikel 121, voor zover het beroep wordt ingesteld door gedeputeerde staten, onderscheidenlijk de commissaris van de Koning"]
  | .staten => ["c. artikel 121, voor zover het beroep niet wordt ingesteld door gedeputeerde staten, onderscheidenlijk de commissaris van de Koning"]

/-- Het bestreden besluit tot indeplaatsstelling. -/
@[artikel "121" 1]
def indeplaatsstellingBesluit (door : Orgaan) : Awb.Besluitgrondslag := ⟨art297_citeertitel, fun v => (indeplaatsstellingBeroep door).any v.onderdelen.contains⟩

/-- **Grijpt de minister in omdat provinciale staten hun werk niet doen, dan kunnen juist zij daar niet tegen in beroep.** De bijlage bij de Awb laat bij art. 121 alleen gedeputeerde staten en de commissaris toe, rechtstreeks bij de Afdeling
bestuursrechtspraak; ieder ander, dus ook provinciale staten, heeft geen beroep. Bij gemeenten noemt de bijlage de raad wel, en bij art. 271a en 274 provinciale staten ook. Dat lijkt een vergissing. -/
theorem indeplaatsstelling_statenGeenBeroep : [Orgaan.staten, .gedeputeerdeStaten, .commissaris].map (fun o => ({ grondslag := indeplaatsstellingBesluit o } : Awb.BeroepenBesluit).vatbaar) = [false, true, true] ∧
    Awb.art8_6_bevoegd (indeplaatsstellingBesluit .gedeputeerdeStaten) = .afdelingBestuursrechtspraak ∧
    ({ grondslag := ⟨"Gemeentewet", (·.onderdelen.any (·.startsWith "b. artikel 124, voor zover het beroep wordt ingesteld door de raad"))⟩ } : Awb.BeroepenBesluit).vatbaar = true := by decide +kernel

/-- Wat bijlage 1 bij de Awb van bezwaar uitzondert. -/
@[artikel "83" 2, artikel "121" 1, artikel "151d" 2]
def zonderBezwaar : Awb.Besluitgrondslag := volgensBijlage "a. de artikelen 83, tweede lid, 121, 151d en 261, eerste lid"

/-- **Tegen een indeplaatsstelling, of een bevel om een getuige te laten halen, is bezwaar niet nodig**: men gaat meteen naar de rechter. Tegen een besluit dat de minister daarna namens de provincie neemt, moet wel eerst bezwaar worden gemaakt,
bij de minister (art. 121d). -/
theorem bezwaar_ofNiet : Awb.art7_1_eerstBezwaar { grondslag := zonderBezwaar } = false ∧ Awb.art7_1_eerstBezwaar { grondslag := { regeling := "Omgevingswet" } } = true ∧ art121d_wederpartij true = .minister := by decide +kernel

end Wetgeving.Provinciewet
