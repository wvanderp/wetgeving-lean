import Wetgeving.Rijk.Gemeentewet.H04c.Ombudsman
import Wetgeving.Rijk.Gemeentewet.H09.Onderzoek
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Commissies
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Inhoud
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Treffen

/-!
# De raad en het samenwerkingsverband: rekenkamer, ombudsman en onderzoek

De Gemeentewet gebruikt de Wet gemeenschappelijke regelingen voor een gedeelde rekenkamer (art. 81l), een gedeelde ombudsman (art. 81y) en een onderzoek door raden samen (art. 155g). Dat onderzoeksrecht vult het
toezicht aan dat deze wet de raad geeft.
-/

namespace Wetgeving.WetGemeenschappelijkeRegelingen

/-- **De raden hebben een onderzoeksrecht precies waar zij geen bestuurslid kunnen ontslaan.** Troffen zij de regeling zelf mee, dan sluit art. 155g lid 2 Gemeentewet het onderzoek uit, maar kunnen zij hun eigen
lid wegsturen (art. 16 lid 4). -/
theorem onderzoek_ofOntslag (o : Gemeentewet.GemeenschappelijkOnderzoek) (g : Getroffen) (hr : o.regelingDoorRaadOfStaten = (g == .alleenRaden || g == .medeRaden)) (h : o.goedIngesteld = true) :
    Aanspraakmiddel.ontslag.heeft g .vertegenwoordiging = false ∧ Aanspraakmiddel.verantwoording.heeft g .vertegenwoordiging = true ∧ o.vorm.eigenBestuur = true := by
  simp only [Gemeentewet.GemeenschappelijkOnderzoek.goedIngesteld, Gemeentewet.GemeenschappelijkOnderzoek.onderzoekbaar, Bool.and_eq_true, hr] at h
  refine ⟨?_, by cases g <;> rfl, h.1.1.1.1.1.1.1.1.1⟩
  cases g <;> simp_all [Aanspraakmiddel.heeft]

/-- **Leden van alle commissies bij een openbaar lichaam moeten voor de onderzoekscommissie verschijnen**, ook van de adviescommissies (art. 155h onder b Gemeentewet noemt art. 24, 24a en 25). Mensen van de provincie
alleen als het een regeling van gemeenten met provincies is. -/
theorem onderzoek_commissies (c : Commissie) (i : Instelling) (h : Hoofdstuk) (_ : c.goedIngesteld i = true) (hb : c.bestaatIn h = true) :
    Gemeentewet.ExtraOnderzochte.vanSamenwerkingsverband.verplicht h = true ∧ h ≠ .caribisch ∧ (Gemeentewet.ExtraOnderzochte.vanProvincie.verplicht h = true ↔ h = .gemeentenProvincies) := by
  cases h <;> simp_all [Gemeentewet.ExtraOnderzochte.verplicht, Commissie.bestaatIn]

/-- Wat de regeling voor een gedeelde ombudsman moet bepalen: een gemeenschappelijk orgaan van raden, voor zover de aard van zijn taak zich daartegen niet verzet (art. 81z Gemeentewet). -/
@[artikel "8" 2, artikel "10" 3, artikel "16" 4]
def ombudsmanregelingBevat (o : Onderdeel) (aardVanTaakVerzetZich : Bool) : Bool := o.verplicht ⟨.gemeenschappelijkOrgaan, .alleenRaden, true, false⟩ && Gemeentewet.art81z_wgrGeldt aardVanTaakVerzetZich

/-- **Een raad kan de gezamenlijke ombudsman niet ontslaan omdat hij het vertrouwen kwijt is, als de aard van dat ambt zich ertegen verzet.** Zonder zo'n bezwaar gelden alle eisen aan een gemeenschappelijk
orgaan. -/
theorem ombudsman_onafhankelijk (o : Onderdeel) (a : Bool) : (ombudsmanregelingBevat o a = true → Gemeentewet.art81z_wgrGeldt a = true) ∧ ombudsmanregelingBevat o true = false ∧ ombudsmanregelingBevat .ontslagLid false = true ∧ ombudsmanregelingBevat .samenstelling false = true ∧
    ombudsmanregelingBevat .vereffening false = false := by refine ⟨by simp [ombudsmanregelingBevat], by simp [ombudsmanregelingBevat, Gemeentewet.art81z_wgrGeldt], by decide, by decide, by decide⟩

/-- Wat voor een gemeenschappelijke rekenkamer niet hoeft te worden geregeld: art. 81l Gemeentewet sluit die artikelen uit. -/
@[artikel "10" 2, artikel "11a", artikel "16" 1, artikel "17" 1, artikel "30" 2]
def rekenkamerVrijVan (o : Onderdeel) : Bool := Gemeentewet.art81l_nietVanToepassing.any fun (a, leden) => a == o.vindplaats.1 && (leden.isEmpty || leden.contains o.vindplaats.2)

/-- **Een gemeenschappelijke rekenkamer heeft een korte regeling**: over wijzigen, opheffen, toe- en uittreden, het belang en het aantal leden. De raden kunnen haar leden niet via deze wet ter verantwoording roepen
of wegsturen; dat zou haar onafhankelijkheid raken. -/
theorem rekenkamer_korteRegeling : Onderdeel.alle.filter (fun o => o.verplicht ⟨.gemeenschappelijkOrgaan, .alleenRaden, true, false⟩ && !rekenkamerVrijVan o) =
    [.wijziging, .opheffing, .toetreding, .voorwaardenUittreding, .gevolgenUittreding, .belang, .aantalLeden] ∧ rekenkamerVrijVan .ontslagLid = true ∧ rekenkamerVrijVan .verantwoordingLid = true := by decide

/-- De raad heeft geen toestemming van zichzelf nodig om een gemeenschappelijke rekenkamer in te stellen, en kan dat met één andere gemeente. -/
theorem rekenkamer_instellen (t : Toestemming) : Orgaan.magTreffen (.vanGemeente .raad) .treffen t = true ∧ (Gemeentewet.Rekenkamerdeelnemers.mk 1 0 0).mogelijk = true ∧ (Gemeentewet.Rekenkamerdeelnemers.mk 0 0 0).mogelijk = false := by
  refine ⟨rfl, by decide, by decide⟩

end Wetgeving.WetGemeenschappelijkeRegelingen
