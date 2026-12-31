import Wetgeving.Europa.RichtlijnRepresentatieveVorderingen.H01.Toepassing
import Wetgeving.Europa.RichtlijnRepresentatieveVorderingen.H02.BevoegdeInstantie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.CollectieveActie

/-!
# Samenhang: de collectieve actie (art. 3:305a–3:305e van het Burgerlijk Wetboek) en Richtlijn (EU) 2020/1828

Art. 3:305a lid 2 onder f en lid 6 gelden voor een belang "als bedoeld in artikel 2, eerste lid" van de richtlijn. Leeskeuze: dat verwijst
naar bijlage I zoals zij nu luidt, dus met de regels die er later bij kwamen.
-/

namespace Wetgeving.BurgerlijkWetboek

open RichtlijnRepresentatieveVorderingen (Bijlageregel Inbreukvordering Instantie Financier art10_toegestaan art6_lid3_procesbevoegd)

/-- De organisatie met haar vordering, waarbij de richtlijn bepaalt of het om een consumentenbelang gaat. -/
def Eiserorganisatie.metVordering (e : Eiserorganisatie) (v : Inbreukvordering) : Eiserorganisatie :=
  { e with consumentenrichtlijn := v.onderRichtlijn }

/-- **Een concurrent mag sinds 2 augustus 2026 geen massaclaim over AI meer betalen.** Toen kwam de AI-verordening in bijlage I, en daarmee
geldt art. 3:305a lid 2 onder f. Een dag eerder was dezelfde organisatie nog ontvankelijk. -/
theorem art3_305a_financier_ai :
    let e : Eiserorganisatie := { waarborgen := { financierVerdacht := true } }
    (e.metVordering ⟨.artificieleIntelligentie, true, true, ⟨2026, 8, 1⟩⟩).ontvankelijk = true ∧
    (e.metVordering ⟨.artificieleIntelligentie, true, true, ⟨2026, 8, 2⟩⟩).ontvankelijk = false := by decide

/-- **Nederland is strenger dan de richtlijn.** Art. 10 van de richtlijn verbiedt een concurrent als financier alleen bij een vordering tot
herstel; art. 3:305a lid 2 onder f ook als de organisatie enkel een verbod vraagt. -/
theorem art3_305a_strengerDanArt10 (v : Inbreukvordering) (h : v.onderRichtlijn = true) (e : Eiserorganisatie)
    (hf : e.waarborgen.financierVerdacht = true) :
    art10_toegestaan false .concurrent false = true ∧ (e.metVordering v).ontvankelijk = false := by
  refine ⟨rfl, ?_⟩
  simp [Eiserorganisatie.metVordering, Eiserorganisatie.ontvankelijk, Eiserorganisatie.waarborgenVoldaan, Eiserorganisatie.lichtRegime, h, hf]

/-- De aanvraag bij de minister, bekeken met de criteria van art. 4 lid 3 van de richtlijn. Over de onafhankelijkheid en de procedures
daarvoor (e) zegt art. 3:305e niets, en ook niet dat die uit de openbare informatie moeten blijken (f: "waaruit blijkt dat zij voldoet aan de
onder a) tot en met e) genoemde criteria"); die drie zijn hier invoer. Leeskeuze: dat zij een rechtspersoon zonder winstoogmerk is, blijkt uit
de statuten op de pagina, en haar lidmaatschapsstructuur uit de statuten en de bestuursstructuur. Tweede leeskeuze: "geen winstoogmerk" (c) is
de eis van art. 3:305a lid 3 onder a, die naar de bestuurders bij de oprichting en hun opvolgers kijkt; andere lezing: alleen het doel van de
rechtspersoon zelf telt. -/
def Aanwijzingsaanvraag.alsInstantie (a : Aanwijzingsaanvraag) (onafhankelijk procedures blijktOnafhankelijkheid : Bool) : Instantie where
  rechtspersoon := a.organisatie.volledigRechtsbevoegd
  maandenActief := a.maandenActief
  statutairBelang := a.consumentenbelang
  winstoogmerk := a.organisatie.winstoogmerk
  insolvent := a.insolventie.any (·.telt)
  onafhankelijk := onafhankelijk
  proceduresTegenInvloed := procedures
  openbareInformatie := [Aanwijzingsinformatie.belangEnActiviteit, .financieringsbronnen, .geenInsolventie].all a.blijktUitPagina.contains && a.organisatie.waarborgen.pagina.contains .statuten &&
    a.organisatie.waarborgen.pagina.contains .bestuursstructuur && a.organisatie.waarborgen.pagina.contains .doelstellingEnWerkwijze && blijktOnafhankelijkheid

/-- **Art. 3:305e zet criterium e van de richtlijn niet om, en criterium f niet voor zover het over e gaat.** Wie de minister moet aanwijzen,
voldoet verder aan art. 4 lid 3. Maar of hij onafhankelijk is van handelaren en financiers, daar procedures voor heeft en dat openbaar maakt,
vraagt het artikel niet. Ontbreekt een van die drie, dan voldoet hij niet aan de richtlijn. -/
theorem art3_305e_criteriumE (a : Aanwijzingsaanvraag) (h : a.aangewezen = true) (onafhankelijk procedures blijktOnafhankelijkheid : Bool) :
    (a.alsInstantie onafhankelijk procedures blijktOnafhankelijkheid).voldoet = (onafhankelijk && procedures && blijktOnafhankelijkheid) := by
  obtain ⟨h0, h1, h2⟩ := a.aangewezen_pagina h
  simp only [Aanwijzingsaanvraag.aangewezen, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  simp only [Aanwijzingsaanvraag.alsInstantie, Instantie.voldoet, h0, h1, h2, h, decide_true, Bool.not_false, Bool.true_and, Bool.and_true]

/-- **Wie de minister aanwijst, kan met een passend doel in andere lidstaten procederen**, want de minister plaatst hem op de lijst (art. 3:305e lid 3), en die is daar het bewijs (art. 6 lid 3 van de richtlijn). In Nederland zelf
opent de lijst voor hem niets: hij kon alleen worden aangewezen met een zetel in Nederland, en art. 3:305c vraagt er een daarbuiten. `b` is dezelfde
organisatie, die het hier via art. 3:305c probeert. -/
theorem art3_305e_naarBuitenland (a : Aanwijzingsaanvraag) (doel : Bool) (b : BuitenlandseEiser) (hb : b.zetelBuitenNederland = !a.zetelInNederland) :
    art6_lid3_procesbevoegd (a.vervolg.contains .opLijstPlaatsen) doel = (a.aangewezen && doel) ∧ a.vervolg.contains .meedelenAanCommissie = a.aangewezen ∧
      (a.aangewezen = true → (CollectieveEiser.buitenlands b).ontvankelijk = false) := by
  refine ⟨?_, ?_, fun h => ?_⟩
  case refine_3 =>
    simp only [Aanwijzingsaanvraag.aangewezen, Bool.and_eq_true] at h
    simp [CollectieveEiser.ontvankelijk, BuitenlandseEiser.ontvankelijk, hb, h]
  all_goals cases h : a.aangewezen <;> simp [Aanwijzingsaanvraag.vervolg, h, art6_lid3_procesbevoegd]

/-- **De Europese lijst opent de deur, maar niet helemaal.** Wie erop staat, is volgens art. 6 lid 3 van de richtlijn procesbevoegd. Art.
3:305c stelt daarnaast eigen eisen, zoals een nauwe band met Nederland; zonder die band is de organisatie hier toch niet ontvankelijk. -/
theorem art3_305c_lijst (b : BuitenlandseEiser) (h : b.rechtssfeer.nauw = false) :
    art6_lid3_procesbevoegd true true = true ∧ (CollectieveEiser.buitenlands b).ontvankelijk = false := by
  simp [art6_lid3_procesbevoegd, CollectieveEiser.ontvankelijk, BuitenlandseEiser.ontvankelijk, overgenomenEisen, h]

end Wetgeving.BurgerlijkWetboek
