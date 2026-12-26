import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.Bezwaar
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Bevoegdheid
import Wetgeving.Rijk.Gemeentewet.H04c.Ombudsman
import Wetgeving.Rijk.Provinciewet.H04c.Ombudsman
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Treffen
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Vernietiging
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H10.Verplicht

/-!
# Naar welke rechter: de Awb en de Wet gemeenschappelijke regelingen

De bijlagen bij de Awb noemen deze wet drie keer: zonder bezwaar (bijlage 1), bij de Afdeling bestuursrechtspraak (bijlage 2, art. 2) en zonder beroep (bijlage 2, art. 1).
-/

namespace Wetgeving.WetGemeenschappelijkeRegelingen

/-- Art. 8:7 lid 1 Awb: de feiten voor beroep tegen een besluit van een samenwerkingsverband. Bij een centrumgemeente is het een besluit van die gemeente, dus ook decentraal. -/
@[artikel "8" 1, artikel "8" 2, artikel "8" 3, artikel "8" 4]
def forumVoor (v : Vorm) (zetel : Awb.Arrondissement) (woonplaats : Option Awb.Arrondissement) : Awb.Forumfeiten := ⟨v.eigenBestuur || v == .centrum, zetel, woonplaats⟩

/-- **Tegen een besluit van een samenwerkingsverband gaat iedereen naar de rechtbank van de plaats van vestiging**, waar hij ook woont. -/
theorem forum_vestiging (v : Vorm) (h : v ≠ .geen) (z : Awb.Arrondissement) (w : Option Awb.Arrondissement) : ∃ f : Awb.Forumfeiten, f = forumVoor v z w ∧ f.decentraal = true ∧ Awb.art8_7_rechtbank f = z := by
  refine ⟨forumVoor v z w, rfl, ?_⟩
  cases v <;> first | exact absurd rfl h | simp [forumVoor, Vorm.eigenBestuur, Awb.art8_7_rechtbank]

/-- Een besluit op grond van deze wet, zoals een bijlage bij de Awb het omschrijft. -/
def volgensBijlage (onderdeel : String) : Awb.Besluitgrondslag := ⟨"Wet gemeenschappelijke regelingen", (·.onderdelen.contains onderdeel)⟩

/-- Een vernietiging van art. 36, 49 of 50h (bijlage 2, art. 2 onder d). -/
@[artikel "36" 1, artikel "50h" 1]
def vernietigingsbesluit : Awb.Besluitgrondslag := volgensBijlage "d. de artikelen 36, eerste lid, 49 gelezen in samenhang met artikel 36, eerste lid, en 50h, eerste lid"

/-- Een aanwijzing of oplegging van art. 99, 100, 103b of 103c (bijlage 2, art. 2 onder f). -/
@[artikel "99" 1, artikel "100" 1, artikel "103b", artikel "103c" 1]
def opleggingsbesluit : Awb.Besluitgrondslag := volgensBijlage "f. de artikelen 99, eerste lid, 100, eerste lid, 103b, en 103c, eerste lid"

/-- Een ontslag wegens verloren vertrouwen (bijlage 1 onder a). -/
@[artikel "16" 4]
def ontslagbesluit : Awb.Besluitgrondslag := volgensBijlage "a. een ontslagbesluit als bedoeld in artikel 16, vierde lid"

/-- **Vernietiging en gedwongen samenwerking gaan meteen naar de hoogste bestuursrechter**; een gewoon besluit van het samenwerkingsverband begint bij de rechtbank. -/
theorem rechter_hoogste : Awb.art8_6_bevoegd vernietigingsbesluit = .afdelingBestuursrechtspraak ∧ Awb.art8_6_bevoegd opleggingsbesluit = .afdelingBestuursrechtspraak ∧
    Awb.art8_6_bevoegd { regeling := "Wet gemeenschappelijke regelingen" } = .rechtbank := by decide +kernel

/-- **Een ontslagen bestuurslid hoeft niet eerst bezwaar te maken.** Tegen een aanwijzing om samen te werken moet dat wel; de argumenten daartegen tellen later bij de oplegging niet meer (art. 103f). -/
theorem bezwaar_ofNiet : Awb.art7_1_eerstBezwaar { grondslag := ontslagbesluit } = false ∧ Awb.art7_1_eerstBezwaar { grondslag := opleggingsbesluit } = true ∧ Opleggingsgrond.tegenAanwijzing.teltMee true = false := by decide +kernel

/-- **Tegen de weigering om te vernietigen staat geen beroep open, tegen de vernietiging zelf wel.** Wie een vernietiging wil afdwingen, staat dus met lege handen. -/
theorem weigering_geenBeroep : let weigering := volgensBijlage "c. de artikelen 36, eerste lid, 49 gelezen in samenhang met artikel 36, eerste lid, en 50h, eerste lid, voor zover het betreft de weigering om een besluit tot vernietiging te nemen en het niet tijdig nemen van een besluit tot vernietiging"
    ({ grondslag := weigering } : Awb.BeroepenBesluit).vatbaar = false ∧ beroepTegen .vernietiging268 true { grondslag := vernietigingsbesluit, uitsluitingen := [.schorsingOfVernietiging] } = true := by decide +kernel

/-- Art. 9:17 onder b Awb: de ombudsman van een deelnemer die de regeling aanwijst, is voor titel 9.2 een ombudsman als elke andere: een verzoek bij de verkeerde gaat door naar de juiste. -/
theorem ombudsman_volgensAwb : ombudsmanVan true = Gemeentewet.Klachtinstantie.gemeentelijkeOmbudsman.volgensAwb ∧ ombudsmanVan true = Provinciewet.Klachtinstantie.provincialeOmbudsman.volgensAwb ∧
    ombudsmanVan false = Provinciewet.Klachtinstantie.nationaleOmbudsman.volgensAwb ∧ ombudsmanVan false = Gemeentewet.Klachtinstantie.nationaleOmbudsman.volgensAwb ∧
    Awb.art9_18_lid2_voldaan true true true true = true := by decide

end Wetgeving.WetGemeenschappelijkeRegelingen
