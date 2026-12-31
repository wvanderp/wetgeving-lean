import Wetgeving.Rijk.WetEconomischeDelicten.H03.Opsporing
import Wetgeving.Rijk.WetEconomischeDelicten.H05.Ontduiking
import Wetgeving.Rijk.WetEconomischeDelicten.H06.Strafbeschikking
import Wetgeving.Rijk.WetEconomischeDelicten.H07.Berechting
import Wetgeving.Rijk.WetEconomischeDelicten.H11.Samenwerking

/-!
# Wet op de economische delicten: hoe de titels in één zaak op elkaar aansluiten

Van opsporing en voorlopige maatregel tot straf, bewind en overlijden.
-/

namespace Wetgeving.WetEconomischeDelicten

open Wetgeving.WetboekVanStrafrecht

/-! ## Opsporing -/

/-- **Een geweigerde vordering heeft drie gevolgen tegelijk**: de ambtenaar mag op kosten van de weigeraar zelf optreden (24a lid 3), de weigering is een economisch delict (26), en daarmee komen ook
de kosten van het overbrengen voor zijn rekening (23 lid 5). Wie mag zwijgen, treft geen van drieën. -/
theorem art24a_26_weigeren (v : Vordering) :
    art24a_lid3_feitelijkOptreden v false true = art24a_medewerkingsplicht v ∧ art26_delict v false true = art24a_medewerkingsplicht v ∧
      art23_lid5_kostenVoorBetrokkene (art26_delict v false true) = art24a_medewerkingsplicht v ∧
      (v.verschoning = true → art24a_medewerkingsplicht v = false) := by
  refine ⟨by simp [art24a_lid3_feitelijkOptreden], by simp [art26_delict], by simp [art23_lid5_kostenVoorBetrokkene, art26_delict], fun h => by simp [art24a_medewerkingsplicht, h]⟩

/-- **Wie niets vraagt, krijgt zijn monster terug maar geen tweede monster en geen uitslag** (21 lid 3, 5 en 6). -/
theorem art21_zonderVerzoek (mogelijk anders : Bool) :
    art21_lid3_tweedeMonster false mogelijk anders = false ∧ (art21_nazorg mogelijk false).uitslagMeedelen = false ∧ (art21_nazorg mogelijk false).teruggavePlicht = mogelijk :=
  ⟨rfl, rfl, rfl⟩

/-- Meenemen is de uitzondering: kan het ter plaatse, dan mag het nooit, en zonder schriftelijk bewijs ook niet (19 lid 3 en 21 lid 4). -/
theorem art19_21_meenemenUitzondering (ter kort bewijs : Bool) (h : art19_21_meenemen ter kort bewijs = true) : ter = false ∧ kort = true ∧ bewijs = true := by
  cases ter <;> cases kort <;> cases bewijs <;> simp_all [art19_21_meenemen]

/-- **Een minister mag zonder overleg een weg versperren, maar geen regels stellen over het stilhouden** (24 lid 1 en 2). -/
theorem art24_overleg : art24_lid1_magRegelsStellen (.ander false) = false ∧ art24_lid2_magVersperren true true (.ander false) = true := by decide

/-- De regels voor buitengewone opsporingsambtenaren (art. 142 lid 4 Wetboek van Strafvordering) gelden voor de douane en aangewezen ambtenaren, niet voor de politie (17 lid 3). Wie zijn bevoegdheden
alleen aan art. 23a ontleent, valt er ook buiten. -/
theorem art17_lid3_wie (r : WetboekVanStrafvordering.Boaregel) (f : WetboekVanStrafvordering.Art141_Functie) (w : Art23a_Wet) (o : Bool) :
    art17_lid3_regels .douane r = true ∧ art17_lid3_regels (.aangewezen o) r = true ∧ art17_lid3_regels (.strafvordering f) r = false ∧
      art17_lid3_regels (.bijzondereWet w) r = false := ⟨rfl, rfl, rfl, rfl⟩

/-- **Soortgelijke voorraad kan verbeurd worden verklaard zonder band met het feit, maar de ambtenaar heeft een machtiging nodig om haar in beslag te nemen** (7 onder e en 18 lid 2). Zonder
veroordeling is er geen verbeurdverklaring. -/
theorem art7_18_soortgelijk (e : Eigenaar) (h : Opsporingshandeling) (hb : h.bevoegdheid = .inbeslagneming true) (hm : h.machtigingOfficier = false) :
    art7_verbeurdverklaring true none e true = true ∧ art7_verbeurdverklaring false none e true = false ∧ h.bevoegd = false :=
  ⟨rfl, rfl, art18_lid2_zonderMachtiging h hb hm⟩

/-! ## Voorlopige maatregelen -/

/-- **Bevinding: art. 28 lid 2 geeft de officier bevelen die hij niet kan gebruiken.** Het verklaart art. 10 lid 1 van toepassing, met de bevelen om bescheiden in te leveren en voorraden te verkopen. Die horen
bij een stillegging, en die kan alleen het gerecht bevelen (29 lid 1 onder a). Voor de officier blijft de eerste zin over: de gevolgen regelen. -/
theorem art28_lid2_zonderStillegging (m : VoorlopigeMaatregel) (b : Art10_Bevel) (h : art28_29_lid2_bevelMogelijk m b = true) :
    Bevelgever.officierVanJustitie.kan m = false ∧ Bevelgever.gerecht.kan m = true := by cases m <;> simp_all [art28_29_lid2_bevelMogelijk, Bevelgever.kan]

/-- Bij de straf geldt hetzelfde: die bevelen horen alleen bij een stillegging, en een bewind zonder bewindvoerder kan niet (10 lid 1). -/
theorem art10_lid1_bijStillegging (b : Art10_Bevel) :
    art10_lid1_bevelMogelijk [.openbaarmaking, .stillegging] b = true ∧ art10_lid1_bevelMogelijk [.openbaarmaking, .verbeurdverklaring] b = false ∧
      art10_lid1_bewindvoerdersInOrde .onderbewindstelling 0 = false ∧ art10_lid1_bewindvoerdersInOrde .herstel 0 = true := by cases b <;> decide

set_option maxRecDepth 8000 in
/-- **Een bevel van de officier werkt zes maanden en is niet te verlengen**; hetzelfde bevel van het gerecht kan een jaar duren (28 en 29 lid 3). -/
theorem bevel_zesMaanden :
    let b (g : Bevelgever) : Bevel := { door := g, gegevenOp := Datum.nr ⟨2024, 2, 9⟩, verlenging := some 6 }
    (b .officierVanJustitie).vanKracht (Datum.nr ⟨2024, 8, 8⟩) = true ∧ (b .officierVanJustitie).vanKracht (Datum.nr ⟨2024, 8, 9⟩) = false ∧
      (b .gerecht).vanKracht (Datum.nr ⟨2025, 2, 8⟩) = true ∧ (b .gerecht).vanKracht (Datum.nr ⟨2025, 2, 9⟩) = false := by decide

set_option maxRecDepth 8000 in
/-- **Na twee maanden moet de verdachte opnieuw worden gehoord** (28 en 29 lid 3, onder 2°). Doet het gerecht meteen wat hij vraagt, dan hoeft het nooit (1°). -/
theorem horenVereist_tweeMaanden (vorige : Option Dag) (nu : Dag) :
    horenVereist false (some (Datum.nr ⟨2026, 11, 4⟩)) (Datum.nr ⟨2027, 1, 3⟩) = false ∧ horenVereist false (some (Datum.nr ⟨2026, 11, 4⟩)) (Datum.nr ⟨2027, 1, 4⟩) = true ∧
      horenVereist false none nu = true ∧ horenVereist true vorige nu = false := by
  refine ⟨by decide, by decide, rfl, rfl⟩

set_option maxRecDepth 8000 in
/-- **Een termijn die op een vrije dag eindigt, loopt door.** Vijf dagen na een verzoek van maandag 4 januari 2027 is het zaterdag; het gerecht heeft dan tot en met maandag 11 januari
(28 lid 3 met de Algemene termijnenwet). Voor beroep tegen een beschikking die op 26 april 2024 is betekend, is de laatste dag maandag 13 mei (30 lid 1). -/
theorem termijnen_vrijeDag :
    beslistermijnVerzoek (Datum.nr ⟨2027, 1, 4⟩) = some (Datum.nr ⟨2027, 1, 11⟩) ∧
      art30_laatsteDag (Datum.nr ⟨2024, 4, 25⟩) (some (Datum.nr ⟨2024, 4, 26⟩)) .verdachte = some (Datum.nr ⟨2024, 5, 13⟩) ∧
      art16_lid3_laatsteDag (Datum.nr ⟨2023, 11, 9⟩) = Datum.nr ⟨2024, 2, 9⟩ := by decide

/-- **Een vergoeding voor een voorlopige maatregel is nooit hoger dan de schade en komt nooit vanzelf** (32 lid 1). Volgde er een passende straf, dan is er niets te vergoeden. -/
theorem art32_grenzen (v : Bool) (schade bedrag : Nat) (a : Art32_Afloop) (h : art32_kanToekennen v schade bedrag a = true) :
    v = true ∧ bedrag ≤ schade ∧ a ≠ .metStrafOfMaatregel false := by
  cases a with
  | zonderStrafOfMaatregel => simpa [art32_kanToekennen] using h
  | metStrafOfMaatregel o => cases o <;> simp_all [art32_kanToekennen]

/-! ## Straf en maatregel -/

/-- **Een andere straf dan die van deze wet kan alleen als een wet dat zegt**, zoals een bestuurlijke boete. Bestuursdwang heeft niet de strekking van straf en valt er buiten (5). -/
theorem art5_andereStraf (w v : Bool) : art5_toegestaan true false w = w ∧ art5_toegestaan false v w = true := by cases w <;> cases v <;> decide

/-- **Twee sprongen op elkaar**: bij goederen van meer dan € 6.875 gaat een boete van de vierde categorie naar de vijfde, en bij een rechtspersoon voor wie dat niet passend is naar de zesde. Van € 27.500 wordt het
€ 1.100.000 (6 lid 1, slot, met art. 23 lid 7 Wetboek van Strafrecht). -/
theorem art6_lid1_tweeSprongen (omzet : Nat) :
    let s : Strafmaximum := ⟨.hechtenis, 6, .vierde⟩
    art6_lid1_boeteRechtspersoon s 6875 true omzet = 27500 ∧ art6_lid1_boeteRechtspersoon s 6875 false omzet = 110000 ∧
      art6_lid1_boeteRechtspersoon s 6876 true omzet = 110000 ∧ art6_lid1_boeteRechtspersoon s 6876 false omzet = 1100000 := ⟨rfl, rfl, rfl, rfl⟩

/-- De zware straf van 6 lid 4 vraagt opzet én een terroristisch doel; ontbreekt een van de twee, dan geldt lid 1. -/
theorem art6_lid4_opzetEnDoel (v : Voorschrift) (o : Bool) (d : Option Art6_Lid4_Doel) :
    art6_lid4_bijDoel v false d = false ∧ art6_lid4_bijDoel v o none = false := by simp [art6_lid4_bijDoel, art6_lid4_geldt]

/-- **Wie de zwaarste straf krijgt, kan zijn rechten veertien jaar kwijt zijn**: acht jaar cel en zes jaar daarboven (6 lid 4 en 7 onder a). Bij alleen een boete is het hooguit zes jaar. Bevinding: voor alleen een
taakstraf noemt de wet geen duur. -/
theorem art7_a_langste : art7_a_duur (.vrijheidsstraf art6_lid4_maximum.maanden) = some (102, 14 * 12) ∧ art7_a_duur .alleenGeldboete = some (6, 6 * 12) ∧
    art7_a_duur .taakstraf = none := by decide

/-- Herstel kost bij de rechter en in een strafbeschikking hetzelfde: de verdachte betaalt, tenzij anders is bepaald (8 onder c en 36 lid 1). -/
theorem art8_36_kosten (anders : Bool) : Art36_Aanwijzing.opKostenVerdachte ⟨true, anders⟩ = art8_c_opKostenVeroordeelde anders := rfl

/-- **De rechter mag de kosten van vernietiging matigen, nooit verhogen** (8a). Wegens gebrek aan draagkracht kan dat alleen als het tekort ook later blijft. -/
theorem art8a_matigen (kosten bedrag : Nat) (h : kosten < bedrag) (a b : Bool) :
    art8a_toegestaan true true kosten bedrag = false ∧ art8a_toegestaan true true kosten 0 = true ∧ art8a_toegestaan false true kosten 0 = false ∧
      art8a_lid2_draagkracht a b false = false ∧ art8a_lid2_draagkracht true b true = true := by
  have : ¬ bedrag ≤ kosten := Nat.not_le.2 h
  cases a <;> cases b <;> simp [art8a_toegestaan, art8a_lid2_draagkracht, art36e_lid5_draagkracht, this]

/-! ## Bewind en overlijden -/

/-- **Wie zelf blijft ondernemen onder bewind, pleegt een nieuw delict, en zijn partner kan zich niet op onwetendheid beroepen.** De daad van beheer zonder machtiging (11 lid 1) is in strijd met de maatregel (33); de
rechtshandeling is nietig tegenover de partner, een neef in de vierde graad is beschermd (35). -/
theorem art11_33_35_onderBewind :
    let inStrijd := !art11_lid1_beheerdaadToegestaan false false false
    art33_delict (.maatregel .onderbewindstelling) inStrijd true = true ∧ art35_nietigTegenover inStrijd { relatie := .echtgenootOfPartner } = true ∧
      art35_nietigTegenover inStrijd { relatie := .bloedOfAanverwant 3 } = true ∧ art35_nietigTegenover inStrijd { relatie := .bloedOfAanverwant 4 } = false ∧
      art35_nietigTegenover inStrijd { relatie := .echtgenootOfPartner, tegenbewijs := true } = false ∧
      art33_delict (.maatregel .onderbewindstelling) (!art11_lid1_beheerdaadToegestaan false true false) true = false := by decide

/-- **De dood maakt een einde aan het bewind, niet aan de verbeurdverklaring** (13), en die kan zelfs na de dood nog worden uitgesproken over wat al in beslag was genomen (16 lid 1). -/
theorem art13_16_overlijden :
    art13_blijftNaOverlijden .verbeurdverklaring = true ∧ art13_blijftNaOverlijden .onderbewindstelling = false ∧
      art16_mogelijk true true true .overleden .verbeurdverklaring = true ∧ art16_mogelijk true true false .overleden .verbeurdverklaring = false := by decide

/-- Bij een onbekende dader is er geen sterfhuis om aan te betekenen; bij een overledene is dat verplicht (16 lid 2 en 6). Voor de belanghebbende geldt daarna wat bij het hof voor de verdachte geldt: gehoord of
behoorlijk opgeroepen (30 lid 2). -/
theorem art16_bekendmakenEnHoren (gehoord opgeroepen : Bool) :
    art16_bekendmakingVolledig .onbekend true 1 false = true ∧ art16_bekendmakingVolledig .overleden true 1 false = false ∧ art16_bekendmakingVolledig .overleden true 0 true = false ∧
      art16_beslissingInOrde true gehoord opgeroepen true = art30_lid2_horenInOrde gehoord opgeroepen := by
  cases gehoord <;> cases opgeroepen <;> decide

/-- **Kwijtschelding van een ontnomen bedrag kan tot drie jaar na de laatste betaling** (10 lid 2 met art. 6:6:26 Wetboek van Strafvordering), ook als de regeling van art. 10 zelf al vaststaat. Zolang er
nog iets openstaat, loopt de termijn niet. De inningsregels van art. 6:4:9 gelden voor uitstel en betaling (6:4:1), maar van art. 6:4:3 alleen lid 1 tot en met 3. -/
theorem art10_lid2_ontneming (betaald nu : Dag) :
    art10_lid2_kwijtscheldingMogelijk (some betaald) nu = decide (nu ≤ Kalender.jarenLater betaald 3) ∧ art10_lid2_kwijtscheldingMogelijk none nu = true ∧
      art10_lid2_inningGeldt "6:4:1" 1 = true ∧ art10_lid2_inningGeldt "6:4:3" 3 = true ∧ art10_lid2_inningGeldt "6:4:3" 4 = false := by
  refine ⟨rfl, rfl, by decide, by decide, by decide⟩

/-! ## Berechting -/

/-- **De raadkamer is openbaar, behalve als later nog iets aan straf of bewind wordt geregeld** (46 en 53 tegenover 10 lid 2). Dan zijn de deuren dicht, de uitspraak openbaar, en staat er geen beroep open. De rechter
begint er niet uit zichzelf aan. -/
theorem art10_46_deuren (zelfde : Bool) :
    raadkamerOpenbaar = true ∧ art10_lid2_rechtsgang.behandelingOpenbaar = false ∧ art10_lid2_rechtsgang.uitspraakOpenbaar = true ∧
      art10_lid2_rechtsgang.rechtsmiddelOpen = false ∧ art10_lid2_laterRegelen zelfde .ambtshalve = false ∧ art10_lid2_laterRegelen zelfde .verzoekVeroordeelde = zelfde := by
  cases zelfde <;> decide

/-- **Marktmisbruik door een kind gaat naar Amsterdam**: de kinderrechter elders is niet bevoegd (45 en 38 lid 2). Bij een ander delict wel. -/
theorem art45_marktmisbruik :
    art45_kinderrechter { wet := .verordening596_2014, artikel := nr!"14" } true false = false ∧ art45_kinderrechter { wet := .verordening596_2014, artikel := nr!"14" } true true = true ∧
      art45_kinderrechter { wet := .winkeltijdenwet, artikel := nr!"2" } true false = true := by decide

/-- Een zuiver economische zaak wordt op de zitting en in raadkamer door dezelfde soort kamer behandeld (38, 39 en 53 lid 1). -/
theorem art53_zelfdeKamer (k : Kamer) : art39_kamerBevoegd ⟨1, 0, false⟩ k = (k == art53_lid1_raadkamer true) := by cases k <;> decide

/-- **Het openbaar ministerie praat mee over de samenwerking, maar de regels gelden niet voor hem**; voor een opsporingsdienst is het andersom (58a lid 1 en 3). -/
theorem art58a_rollen : [Art58a_Deelnemer.opsporingsinstantie, .bestuursorgaan, .openbaarMinisterie].map (fun d => (art58a_lid1_regelsVoor d, art58a_lid3_overlegMet d)) =
    [(true, false), (true, true), (false, true)] := by decide

end Wetgeving.WetEconomischeDelicten
