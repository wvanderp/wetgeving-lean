import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Hypotheek
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verbintenissen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Woonruimte
import Wetgeving.Rijk.Huisvestingswet2014.H02.Vergunning

/-!
# Burgerlijk Wetboek Boek 7, titel 4, afdeling 5: medehuur en voortzetting van de huur (art. 7:266–7:270b)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Een echtgenoot is vanzelf medehuurder, een ander alleen na een verzoek. Hoofdverblijf, duurzame gemeenschappelijke huishouding en financiële waarborg zijn feiten en open normen, en dus invoer. De indeplaatsstelling bij bedrijfsruimte (art. 7:307) staat hier ook, omdat zij dezelfde opzet heeft.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (datumVan)

/-! ## De echtgenoot als medehuurder (art. 7:266) -/

/-- Waar de echtgenoot of partner van de huurder woont (art. 7:266 lid 1 en 4). -/
@[artikel "7:266" 1, artikel "7:266" 4]
inductive Partnerverblijf where
  | inDeWoning
  /-- Lid 4: tijdelijk niet in de woning, door een voorlopige voorziening van de rechter, een afspraak rond de scheiding of het einde van het partnerschap. -/
  | wegWegensScheiding
  /-- Zijn hoofdverblijf is ergens anders. -/
  | elders
  deriving DecidableEq, Repr

/-- Art. 7:266 lid 1 en 4: is de echtgenoot of geregistreerde partner medehuurder? Van rechtswege, zolang de woning zijn hoofdverblijf is. Wanneer het huwelijk werd gesloten, maakt niet uit. Ook een van tafel en bed gescheiden echtgenoot is nog echtgenoot. -/
@[artikel "7:266" 1, artikel "7:266" 4]
def Partnerverblijf.medehuurder (v : Partnerverblijf) (relatie : Relatie) : Bool := relatie != .geeindigd && v != .elders

vereist WetboekVanBurgerlijkeRechtsvordering art "822" lid 1 voor Partnerverblijf.medehuurder omdat "de rechter geeft een echtgenoot tijdens het geding het uitsluitend gebruik van de woning"

/-- **Wie tijdens de scheiding het huis uit moet, blijft medehuurder; na de scheiding niet meer.** Wie echt ergens anders gaat wonen, verliest het meteen. -/
@[verkeerdeVerwijzing in "7:266" lid 4, staat WetboekVanBurgerlijkeRechtsvordering "826" lid 1 onder "a", bedoeld WetboekVanBurgerlijkeRechtsvordering "822" lid 1 onder "a"]
theorem art7_266_scheiding (v : Partnerverblijf) (r : Relatie) : Partnerverblijf.wegWegensScheiding.medehuurder .gehuwd = true ∧ Partnerverblijf.inDeWoning.medehuurder .geregistreerd = true ∧ Partnerverblijf.inDeWoning.medehuurder .tafelEnBedGescheiden = true ∧
    v.medehuurder .geeindigd = false ∧ Partnerverblijf.elders.medehuurder r = false := by
  refine ⟨rfl, rfl, rfl, by cases v <;> rfl, by cases r <;> rfl⟩

/-- Art. 7:266 lid 2 en 7:267 lid 4: is de medehuurder voor deze verplichting aansprakelijk? Niet voor wat al opeisbaar was voordat hij medehuurder werd. -/
@[artikel "7:266" 2, artikel "7:267" 4, artikel "7:268" 4]
def medehuurderAansprakelijk (medehuurderSinds opeisbaar : Dag) : Bool := decide (medehuurderSinds ≤ opeisbaar)

/-- Art. 7:266 lid 2 en 7:267 lid 4: wat de verhuurder van de medehuurder kan vorderen: hij is hoofdelijk verbonden (art. 6:6 en 6:7), dus alles. -/
@[artikel "7:266" 2, artikel "7:267" 4, artikel "7:268" 4]
def medehuurderVordering (medehuurderSinds opeisbaar huur aantal : Nat) : Nat × Nat := if medehuurderAansprakelijk medehuurderSinds opeisbaar then VerdelingAansprakelijkheid.hoofdelijk.teVorderen huur aantal else (0, 1)

/-- **Trouwen met een huurder met schulden maakt je niet aansprakelijk voor zijn oude huur, wel voor elke volgende maand, en dan voor het geheel.** -/
theorem art7_266_oudeHuur (d h n : Nat) : medehuurderVordering (d + 1) d h n = (0, 1) ∧ medehuurderVordering d d h n = (h, 1) := by
  simp [medehuurderVordering, medehuurderAansprakelijk, VerdelingAansprakelijkheid.teVorderen, Nat.not_succ_le_self]

/-- Hoe iemand tegenover de verhuurder staat. -/
@[artikel "7:266" 3, artikel "7:266" 5, artikel "7:267" 5]
inductive Huurpositie where
  | huurder | medehuurder | geen
  deriving DecidableEq, Repr

/-- Art. 7:266 lid 3 en 7:267 lid 5: eindigt de huur voor de huurder, dan wordt de medehuurder huurder. -/
@[artikel "7:266" 3, artikel "7:267" 5]
def Huurpositie.naEindeHuurder : Huurpositie → Huurpositie
  | .medehuurder => .huurder
  | .huurder | .geen => .geen

/-- Art. 7:266 lid 5: de positie van een partner na de scheiding. `aangewezen`: de rechter bepaalde op verzoek dat hij (`some true`) of de ander (`some false`) huurder is; `none`: niemand vroeg erom. Zonder verzoek blijft de huurder huurder en is de ander geen echtgenoot meer. -/
@[artikel "7:266" 5]
def Huurpositie.naScheiding (p : Huurpositie) (aangewezen : Option Bool) : Huurpositie := match aangewezen, p with
  | some true, _ => .huurder
  | some false, _ => .geen
  | none, .medehuurder => .geen
  | none, p => p

/-- Art. 7:266 lid 5, tweede en derde zin: de positie op dag `d` nadat de rechter `toegewezen` aan deze partner (`true`) of aan de ander (`false`) gaf. Op de dag van ingang die de rechter bepaalt, begint de huur met de een en eindigt die met de ander; tot dan verandert er niets. -/
@[artikel "7:266" 5]
def Huurpositie.naToewijzing (p : Huurpositie) (toegewezen : Bool) (ingang d : Dag) : Huurpositie := if ingang ≤ d then p.naScheiding (some toegewezen) else p

/-- **De woning gaat op één dag van de een naar de ander over**: er is nooit een dag zonder huurder of met twee (art. 7:266 lid 5). Wijst de rechter de woning aan de medehuurder toe, dan is de ander tot en met de dag ervoor huurder. -/
theorem art7_266_lid5_ingang (i d : Dag) : (Huurpositie.huurder.naToewijzing false i d = .huurder ↔ d < i) ∧ (Huurpositie.medehuurder.naToewijzing true i d = .huurder ↔ i ≤ d) ∧ Huurpositie.huurder.naToewijzing false i i = .geen ∧
    Huurpositie.medehuurder.naToewijzing true i i = .huurder ∧ Huurpositie.huurder.naToewijzing true i d = .huurder ∧ Huurpositie.medehuurder.naToewijzing false i i = .geen := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Huurpositie.naToewijzing, Huurpositie.naScheiding] <;> (try split) <;> simp_all <;> omega

/-- **Wie het contract niet tekende, moet bij de scheiding zelf om de woning vragen.** Zegt de ander alleen maar op, dan wordt hij huurder; na de scheiding zonder verzoek heeft hij niets. -/
theorem art7_266_vragen (p : Huurpositie) : Huurpositie.medehuurder.naScheiding none = .geen ∧ Huurpositie.medehuurder.naScheiding (some true) = .huurder ∧ Huurpositie.huurder.naScheiding (some false) = .geen ∧ Huurpositie.huurder.naScheiding none = .huurder ∧
    Huurpositie.medehuurder.naEindeHuurder = .huurder ∧ p.naEindeHuurder ≠ .medehuurder := by cases p <;> decide

/-- **Voor de bank is een medehuurder ook huurder** (art. 3:264 lid 8): neemt zij het huis in beheer of onder zich, dan kan zij dat niet tegen de echtgenoot inroepen die er woont (art. 3:267 lid 4). Na de scheiding is dat voorbij. -/
theorem art7_266_hypotheek (r : Relatie) (h : r ≠ .geeindigd) (i : Inbezitname) (b m : Bool) : let partner (r : Relatie) : AanwezigeInOnderpand := { goed := .woonruimte, medehuurder := Partnerverblijf.inDeWoning.medehuurder r }
    art3_264_huurder false (Partnerverblijf.inDeWoning.medehuurder r) = true ∧ i.inroepbaarTegen b m (partner r) = false ∧ (Inbezitname.onderZichNemen true).inroepbaarTegen true true (partner .geeindigd) = true := by
  have hm : Partnerverblijf.inDeWoning.medehuurder r = true := by cases r <;> first | rfl | exact absurd rfl h
  refine ⟨by rw [hm]; rfl, ?_, by decide⟩
  simp [Inbezitname.inroepbaarTegen, hm, art3_264_huurder, Verhuurgoed.woonOfBedrijfsruimte]

/-- **Een inwonende echtgenoot hoeft voor de bank niet weg zonder verlof van de rechter, ook als alleen de ander het huurcontract tekende** (art. 3:264 lid 5 en 8). Voor wie later medehuurder werd: `art3_264_lid8_vriendin`. -/
theorem art3_264_lid8_echtgenoot (r : Relatie) (h : r ≠ .geeindigd) : let weg (medehuurder verlof : Bool) := ({ goed := .woonruimte, moetOntruimen := true, verlof } : Huurbeding).inroepbaar .hypotheekhouder (art3_264_wederpartij false medehuurder)
    weg (Partnerverblijf.inDeWoning.medehuurder r) false = false ∧ weg (Partnerverblijf.inDeWoning.medehuurder r) true = true := by
  have hm : Partnerverblijf.inDeWoning.medehuurder r = true := by cases r <;> first | rfl | exact absurd rfl h
  rw [hm]; decide

/-- **De huurder van een vakantiehuisje kan zonder verlof van de rechter weg als de bank het huurbeding inroept, een gewone huurder niet** (art. 3:264 lid 5): het verlof hoort bij huur waarop art. 7:271 tot en met 7:277 van toepassing zijn, en bij gebruik van korte duur zijn die dat niet (art. 7:232 lid 2). Leeskeuze: ook bij een hospita in de eerste
negen maanden is geen verlof nodig, omdat dan alleen een deel van art. 7:271 geldt (lid 3). Andere lezing: dat deel is genoeg. -/
theorem art3_264_lid5_vakantiehuis : let beding (w : Woonhuur) (d : Dag) : Huurbeding := { goed := .woonruimte, moetOntruimen := true, huurbescherming := w.geldt .beslissingRechter d }; let huis : Woonhuur := { object := voorbeeldHuis, ingegaan := 100 }; let kamer : Woonhuur := { object := voorbeeldKamer, ingegaan := Datum.nr ⟨2026, 1, 15⟩, bijVerhuurderInHuis := true }
    (beding huis 200).inroepbaar = false ∧ (beding { huis with naarAardKort := true } 200).inroepbaar = true ∧ (beding kamer (Datum.nr ⟨2026, 10, 14⟩)).inroepbaar = true ∧ (beding kamer (Datum.nr ⟨2026, 10, 15⟩)).inroepbaar = false := by decide +kernel

/-! ## Een ander als medehuurder (art. 7:267) -/

/-- Een verzoek om iemand medehuurder te maken (art. 7:267 lid 1 en 3). -/
@[artikel "7:267" 1, artikel "7:267" 3]
structure Medehuurverzoek where
  /-- De dag vanaf wanneer deze persoon in de woning zijn hoofdverblijf heeft én een duurzame gemeenschappelijke huishouding met de huurder; `none`: een van beide ontbreekt. -/
  samenSinds : Option Dag
  /-- Het verzoek komt van de huurder, deze persoon en een eventuele andere medehuurder samen. -/
  gezamenlijk : Bool := true
  /-- De dag van het verzoek aan de verhuurder. -/
  gevraagd : Dag
  /-- De dag waarop de verhuurder schriftelijk instemde. -/
  ingestemd : Option Dag := none
  /-- De vordering wil deze persoon kennelijk alleen op korte termijn huurder maken. -/
  alleenVoorDePositie : Bool := false
  /-- Hij biedt financieel genoeg waarborg. -/
  financieelInOrde : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:267 lid 1: de laatste dag waarop de verhuurder kan instemmen: drie maanden na het verzoek. -/
@[artikel "7:267" 1]
def Medehuurverzoek.antwoordUiterlijk (m : Medehuurverzoek) : Dag := huurtermijnNa m.gevraagd (.maanden 3)

/-- Art. 7:267 lid 1: kunnen zij op dag `d` naar de rechter? Als de verhuurder niet binnen drie maanden schriftelijk instemde. -/
@[artikel "7:267" 1]
def Medehuurverzoek.naarRechter (m : Medehuurverzoek) (d : Dag) : Bool := m.gezamenlijk && m.samenSinds.isSome && decide (m.antwoordUiterlijk < d) && !m.ingestemd.any (· ≤ m.antwoordUiterlijk)

/-- Art. 7:267 lid 3: wijst de rechter de vordering op dag `d` toe? Hij kan alleen weigeren bij minder dan twee jaar samen, een schijnverzoek of te weinig financiële waarborg. -/
@[artikel "7:267" 1, artikel "7:267" 3]
def Medehuurverzoek.toewijsbaar (m : Medehuurverzoek) (d : Dag) : Bool := m.naarRechter d && m.samenSinds.any (fun s => decide (naMaandenVanaf s 24 ≤ d)) && !m.alleenVoorDePositie && m.financieelInOrde

/-- **Je vriendin is na twee jaar samenwonen medehuurder te maken, ook tegen de zin van de verhuurder.** Hij heeft drie maanden om ja te zeggen; daarna beslist de rechter. Een huisgenoot zonder gezamenlijke huishouding komt er niet in. -/
theorem art7_267_vriendin : let m : Medehuurverzoek := { samenSinds := some (Datum.nr ⟨2024, 7, 1⟩), gevraagd := Datum.nr ⟨2026, 3, 2⟩ }; let juli := Datum.nr ⟨2026, 7, 1⟩
    m.toewijsbaar juli = true ∧ m.toewijsbaar (juli - 1) = false ∧ m.naarRechter (Datum.nr ⟨2026, 6, 2⟩) = false ∧ m.naarRechter (Datum.nr ⟨2026, 6, 3⟩) = true ∧ Medehuurverzoek.toewijsbaar { m with samenSinds := none } juli = false ∧
    Medehuurverzoek.toewijsbaar { m with gezamenlijk := false } juli = false ∧ Medehuurverzoek.toewijsbaar { m with alleenVoorDePositie := true } juli = false ∧ Medehuurverzoek.toewijsbaar { m with financieelInOrde := false } juli = false ∧
    Medehuurverzoek.naarRechter { m with ingestemd := some (Datum.nr ⟨2026, 6, 2⟩) } juli = false := by decide +kernel

/-- Art. 7:267 lid 1: is deze persoon medehuurder geworden op of voor dag `d`? Dat wordt hij op de dag waarop de verhuurder schriftelijk instemde, of op het tijdstip dat het vonnis bepaalt. `vonnis`: de dag van een toewijzend vonnis en de ingangsdag daarin. Tussen de vordering en die ingangsdag is hij het nog niet. Het einde (lid 5) staat in `Huurpositie.behoudt`. -/
@[artikel "7:267" 1]
def Medehuurverzoek.medehuurderOp (m : Medehuurverzoek) (vonnis : Option (Dag × Dag)) (d : Dag) : Bool :=
  (m.gezamenlijk && m.samenSinds.isSome && m.ingestemd.any (· ≤ d)) || vonnis.any fun (op, ingang) => m.toewijsbaar op && decide (ingang ≤ d)

/-- **Ook een vriendin die medehuurder werd, hoeft voor de bank niet weg zonder verlof** (art. 3:264 lid 5 en 8, art. 7:267 lid 1), vanaf de dag die het vonnis bepaalt of waarop de verhuurder instemde. Eerder, of als de rechter haar niet kon toewijzen, wordt het beding niet tegen haar als huurder ingeroepen en heeft zij ook de
bescherming van een huurder niet: zij woont er dan alleen door de huurder. Leeskeuze: lid 8 geldt ook voor wie met instemming van de verhuurder medehuurder werd. -/
theorem art3_264_lid8_vriendin : let m : Medehuurverzoek := { samenSinds := some (Datum.nr ⟨2024, 7, 1⟩), gevraagd := Datum.nr ⟨2026, 3, 2⟩ }; let juli := Datum.nr ⟨2026, 7, 1⟩; let ingang := Datum.nr ⟨2026, 11, 1⟩; let vonnis := some (Datum.nr ⟨2026, 10, 5⟩, ingang)
    let wederpartij (m : Medehuurverzoek) (v : Option (Dag × Dag)) (d : Dag) := art3_264_wederpartij false (m.medehuurderOp v d); let inroepbaar (d : Dag) (verlof : Bool) := ({ goed := .woonruimte, moetOntruimen := true, verlof } : Huurbeding).inroepbaar .hypotheekhouder (wederpartij m vonnis d)
    wederpartij m vonnis ingang = .huurderOfPachter ∧ inroepbaar ingang false = false ∧ inroepbaar ingang true = true ∧ wederpartij m vonnis (ingang - 1) = .ander ∧ wederpartij m none ingang = .ander ∧ wederpartij m (some (juli - 1, juli)) ingang = .ander ∧
    (let ja := { m with ingestemd := some (Datum.nr ⟨2026, 5, 1⟩) }
     wederpartij ja none (Datum.nr ⟨2026, 5, 1⟩) = .huurderOfPachter ∧ wederpartij ja none (Datum.nr ⟨2026, 4, 30⟩) = .ander ∧ wederpartij { ja with gezamenlijk := false } none juli = .ander ∧ wederpartij { ja with samenSinds := none } none juli = .ander) := by decide +kernel

/-- Art. 7:267 lid 2: kan de verhuurder de huur nog laten ontbinden of opzeggen omdat de huurder in strijd met het contract samenwoont? Na een verzoek om medehuur niet meer. -/
@[artikel "7:267" 2]
def art7_267_samenwonenAlsGrond (verboden verzoekGedaan : Bool) : Bool := verboden && !verzoekGedaan

/-- **Een verbod om samen te wonen verliest zijn kracht door de brief aan de verhuurder**, ook als hij het verzoek weigert. -/
theorem art7_267_verbod (v : Bool) : art7_267_samenwonenAlsGrond v true = false ∧ art7_267_samenwonenAlsGrond true false = true ∧ art7_267_samenwonenAlsGrond false false = false := by cases v <;> decide

/-- Art. 7:267 lid 5: is iemand nog medehuurder? Niet als hij zijn hoofdverblijf ergens anders heeft of als de huur voor hem eindigde. -/
@[artikel "7:267" 5, artikel "7:268" 4]
def Huurpositie.behoudt (p : Huurpositie) (hoofdverblijf huurGeeindigd : Bool) : Huurpositie := match p with
  | .medehuurder => if hoofdverblijf && !huurGeeindigd then .medehuurder else .geen
  | p => if huurGeeindigd then .geen else p

/-- **Een medehuurder die verhuist, is weg; een huurder die verhuist, blijft huurder** en moet dus zelf opzeggen. -/
theorem art7_267_verhuizen : Huurpositie.medehuurder.behoudt false false = .geen ∧ Huurpositie.huurder.behoudt false false = .huurder ∧ Huurpositie.huurder.behoudt true true = .geen ∧ Huurpositie.medehuurder.behoudt true false = .medehuurder ∧ Huurpositie.medehuurder.behoudt true true = .geen := by decide

/-- Een vordering om na het vertrek van de huurder te mogen blijven, waar een huisvestingsvergunning nodig is (art. 7:267 lid 6 en 7:268 lid 3 onder c). -/
@[artikel "7:267" 6]
structure Voortzettingsvordering where
  stelsel : Huisvestingswet2014.Vergunningstelsel := {}
  /-- De dag waarop hij huurder werd. -/
  huurderSinds : Dag
  gevorderd : Option Dag := none
  /-- De dag waarop onherroepelijk is beslist. -/
  beslist : Option Dag := none
  deriving DecidableEq, Repr

/-- **Wie op 29 februari 2024 ging samenwonen, heeft op 1 maart 2026 twee jaar vol** (art. 7:267 lid 3 onder a). Vroegen zij het op 28 februari 2027, dan heeft de verhuurder tot en met 31 mei (lid 1). -/
theorem art7_267_korteMaand : let m : Medehuurverzoek := { samenSinds := some (Datum.nr ⟨2024, 2, 29⟩), gevraagd := Datum.nr ⟨2025, 11, 3⟩ }; let maart := Datum.nr ⟨2026, 3, 1⟩
    m.toewijsbaar maart = true ∧ m.toewijsbaar (maart - 1) = false ∧ Medehuurverzoek.antwoordUiterlijk { m with gevraagd := Datum.nr ⟨2027, 2, 28⟩ } = Datum.nr ⟨2027, 5, 31⟩ := by decide +kernel

/-- Art. 7:267 lid 6: de laatste dag voor de vordering, acht weken nadat hij huurder werd. -/
@[artikel "7:267" 6]
def Voortzettingsvordering.uiterlijk (v : Voortzettingsvordering) : Dag := huurtermijnEinde v.huurderSinds (.weken 8)

/-- Art. 7:267 lid 6: zet de vroegere medehuurder de huur op dag `d` voort? Niet voordat hij huurder is geworden. Waar geen vergunning nodig is daarna altijd. Anders zolang de vordering loopt, en daarna alleen als hij de vergunning heeft. Leeskeuze: in de eerste acht weken mag hij ook zonder vordering blijven. Een vordering van voordat hij huurder werd, telt naar de letter niet: zij is niet "binnen acht weken na het tijdstip waarop hij huurder is geworden" ingesteld. Andere lezing, naar de strekking: wie er zo vroeg bij is, is zeker op tijd. -/
@[artikel "7:267" 6]
def Voortzettingsvordering.voortgezet (v : Voortzettingsvordering) (d : Dag) : Bool :=
  decide (v.huurderSinds ≤ d) && (!v.stelsel.aangewezen || match v.gevorderd.filter (fun g => decide (v.huurderSinds ≤ g) && decide (g ≤ v.uiterlijk)) with
    | none => decide (d ≤ v.uiterlijk)
    | some _ => v.beslist.all (d < ·) || v.stelsel.magBewonen)

/-- **In een stad met woonruimteverdeling moet een achterblijver binnen acht weken naar de rechter én een vergunning hebben.** Zonder vergunning mag hij blijven tot de uitspraak vaststaat. -/
theorem art7_267_vergunning (d : Dag) : let s := Datum.nr ⟨2026, 3, 12⟩; let v : Voortzettingsvordering := { stelsel := { aangewezen := true }, huurderSinds := s }; let later := Datum.nr ⟨2026, 12, 1⟩
    v.voortgezet (s + 56) = true ∧ v.voortgezet (s + 57) = false ∧ Voortzettingsvordering.voortgezet { v with gevorderd := some (s + 56) } later = true ∧ Voortzettingsvordering.voortgezet { v with gevorderd := some (s + 57) } later = false ∧
    Voortzettingsvordering.voortgezet { v with gevorderd := some s, beslist := some later } later = false ∧ Voortzettingsvordering.voortgezet { v with gevorderd := some s, beslist := some later, stelsel := { aangewezen := true, vergunning := true } } later = true ∧
    (s ≤ d → Voortzettingsvordering.voortgezet { v with stelsel := {} } d = true) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun h => ?_⟩
  simp only [Voortzettingsvordering.voortgezet, decide_eq_true h]; rfl

/-- **Wie al naar de rechter gaat voordat hij huurder is, moet dat daarna opnieuw doen** (art. 7:267 lid 6, naar de letter). Huurder sinds 1 juni 2026: een vordering van 15 mei telt niet, en na 27 juli is het voorbij. Op 1 mei was hij nog medehuurder en zette hij niets voort, ook waar geen vergunning nodig is. -/
theorem art7_267_teVroeg : let j := Datum.nr ⟨2026, 6, 1⟩; let v (g : Option Dag) : Voortzettingsvordering := { stelsel := { aangewezen := true }, huurderSinds := j, gevorderd := g }; let mei (n : Nat) := Datum.nr ⟨2026, 5, n⟩; let dec := Datum.nr ⟨2026, 12, 1⟩
    (v (some (mei 15))).voortgezet dec = false ∧ (v (some (mei 15))).voortgezet (Datum.nr ⟨2026, 7, 27⟩) = true ∧ (v (some (mei 15))).voortgezet (Datum.nr ⟨2026, 7, 28⟩) = false ∧ (v (some (j - 1))).voortgezet dec = false ∧ (v (some j)).voortgezet dec = true ∧
    (v none).voortgezet (mei 1) = false ∧ (v none).voortgezet j = true ∧ Voortzettingsvordering.voortgezet { v none with stelsel := {} } (mei 1) = false := by decide +kernel

/-- Art. 7:267 lid 7 en 7:268 lid 4: moet een van de huurders eruit op vordering van een ander? Als dat naar billijkheid geboden is, en altijd als hij medehuurder werd zonder dat de eiser aan het verzoek of de vordering meedeed. -/
@[artikel "7:267" 7, artikel "7:268" 4]
def art7_267_lid7_eruit (billijkheidGebiedt eiserVroegMee : Bool) : Bool := billijkheidGebiedt || !eiserVroegMee

/-- **Wie zijn vriend zelf medehuurder maakte, krijgt hem er alleen uit als de billijkheid dat gebiedt.** Deed hij niet aan het verzoek mee, dan altijd. -/
theorem art7_267_eruit (b : Bool) : art7_267_lid7_eruit false true = false ∧ art7_267_lid7_eruit true true = true ∧ art7_267_lid7_eruit b false = true := by cases b <;> decide

/-! ## Na het overlijden van de huurder (art. 7:268 en 7:268a) -/

/-- De eerste dag van de `n`-de maand na dag `d`. -/
def eersteVanMaandNa (d : Dag) (n : Nat) : Dag := (Datum.plusMaanden ⟨(datumVan d).jaar, (datumVan d).maand, 1⟩ n).nr

/-- Art. 7:268 lid 1 en 2: tegen welke dag een nabestaande die de huur voortzette, weer af kan: de eerste dag van de tweede maand na de opzegging. `none`: voor het overlijden of later dan zes maanden erna, of niet bij exploot of aangetekende brief. -/
@[artikel "7:268" 1, artikel "7:268" 2]
def art7_268_opzegging (overleden opgezegd : Dag) (exploitOfAangetekend : Bool) : Option Dag := if exploitOfAangetekend && decide (overleden ≤ opgezegd) && decide (opgezegd ≤ termijnEindeMaanden overleden 6) then some (eersteVanMaandNa opgezegd 2) else none

/-- Iemand die bij de overleden huurder woonde maar geen medehuurder was (art. 7:268 lid 2 en 3). -/
@[artikel "7:268" 2, artikel "7:268" 3]
structure Huurachterblijver where
  overleden : Dag
  /-- Hoofdverblijf in de woning en een duurzame gemeenschappelijke huishouding met de huurder. -/
  hoofdverblijf : Bool := true
  gemeenschappelijkeHuishouding : Bool := true
  financieelInOrde : Bool := true
  stelsel : Huisvestingswet2014.Vergunningstelsel := {}
  gevorderd : Option Dag := none
  /-- De dag waarop onherroepelijk is beslist. -/
  beslist : Option Dag := none
  /-- De rechter wees de vordering af om een reden die lid 3 niet noemt. Dat kan: hij wijst "in ieder geval" af om de redenen van lid 3, en niet "slechts" daarom, zoals in art. 7:267 lid 3. -/
  andersAfgewezen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:268 lid 2: heeft hij recht om de eerste zes maanden te blijven? -/
@[artikel "7:268" 2]
def Huurachterblijver.huisgenoot (a : Huurachterblijver) : Bool := a.hoofdverblijf && a.gemeenschappelijkeHuishouding

/-- Art. 7:268 lid 3: moet de rechter de vordering afwijzen? -/
@[artikel "7:268" 3]
def Huurachterblijver.afwijzen (a : Huurachterblijver) : Bool := !a.huisgenoot || !a.financieelInOrde || !a.stelsel.magBewonen

/-- Art. 7:268 lid 2 en 3: zet hij de huur op dag `d` voort? Vanaf het overlijden zes maanden vanzelf, daarna zolang over een tijdige vordering niet onherroepelijk is beslist, en blijvend als die is toegewezen. -/
@[artikel "7:268" 2, artikel "7:268" 3]
def Huurachterblijver.voortgezet (a : Huurachterblijver) (d : Dag) : Bool :=
  let halfJaar := termijnEindeMaanden a.overleden 6
  a.huisgenoot && decide (a.overleden ≤ d) && (decide (d ≤ halfJaar) || (a.gevorderd.any (fun g => decide (a.overleden ≤ g) && decide (g ≤ halfJaar)) && (a.beslist.all (d < ·) || !(a.afwijzen || a.andersAfgewezen))))

/-- **Een inwonend kind mag na de dood van moeder een half jaar blijven, en langer als de rechter dat op tijd toestaat.** Overleden op 1 maart 2026: vorderen uiterlijk op 1 september. Wie de huur niet kan betalen, moet er na de uitspraak uit. -/
theorem art7_268_kind : let o := Datum.nr ⟨2026, 3, 1⟩; let half := Datum.nr ⟨2026, 9, 1⟩; let later := Datum.nr ⟨2027, 6, 1⟩; let a : Huurachterblijver := { overleden := o }
    a.voortgezet half = true ∧ a.voortgezet (half + 1) = false ∧ Huurachterblijver.voortgezet { a with gevorderd := some half } later = true ∧ Huurachterblijver.voortgezet { a with gevorderd := some (half + 1) } later = false ∧
    Huurachterblijver.voortgezet { a with gevorderd := some half, beslist := some later } later = true ∧ Huurachterblijver.voortgezet { a with gevorderd := some half, beslist := some later, financieelInOrde := false } later = false ∧
    Huurachterblijver.voortgezet { a with gevorderd := some half, financieelInOrde := false } later = true ∧ Huurachterblijver.voortgezet { a with gevorderd := some half, beslist := some later, stelsel := { aangewezen := true } } later = false ∧
    Huurachterblijver.voortgezet { a with gemeenschappelijkeHuishouding := false } o = false ∧ Huurachterblijver.voortgezet { a with hoofdverblijf := false } o = false ∧
    art7_268_opzegging o (Datum.nr ⟨2026, 4, 20⟩) true = some (Datum.nr ⟨2026, 6, 1⟩) ∧ art7_268_opzegging o half true = some (Datum.nr ⟨2026, 11, 1⟩) ∧ art7_268_opzegging o (half + 1) true = none ∧ art7_268_opzegging o half false = none := by decide +kernel

/-- **Overlijdt de huurder op 28 februari, dan heeft een huisgenoot tot en met 31 augustus** om te blijven, op te zeggen of naar de rechter te gaan (art. 7:268 lid 1 en 2): de zes maanden beginnen op 1 maart, net als bij de erfgenamen (art. 7:229 lid 2). -/
theorem art7_268_eindeFebruari : let o := Datum.nr ⟨2026, 2, 28⟩; let aug := Datum.nr ⟨2026, 8, 31⟩; let a : Huurachterblijver := { overleden := o }; let n : Huurdersnalatenschap := { overleden := o, erfgenamen := 2, ervendeKinderen := 2 }; let i : Ingebruikgeving := { object := .zaak voorbeeldWoning .kleinhandel true, redelijkeBezwarenVerwacht := true }
    a.voortgezet aug = true ∧ a.voortgezet (aug + 1) = false ∧ Huurachterblijver.voortgezet { a with gevorderd := some aug } (aug + 99) = true ∧ Huurachterblijver.voortgezet { a with gevorderd := some (aug + 1) } (aug + 99) = false ∧ art7_268_opzegging o aug true = some (Datum.nr ⟨2026, 10, 1⟩) ∧ art7_268_opzegging o (aug + 1) true = none ∧
    n.magOpzeggen .erfgenamen i ⟨aug, aug + 200, []⟩ = true ∧ n.magOpzeggen .erfgenamen i ⟨aug + 1, aug + 200, []⟩ = false := by decide +kernel

/-- **Zolang de huurder leeft, valt er niets voort te zetten** (art. 7:268 lid 1 en 2). Overleden op 1 maart 2026: een opzegging of vordering van 1 februari telt niet, een van 1 maart wel. -/
theorem art7_268_voorOverlijden : let o := Datum.nr ⟨2026, 3, 1⟩; let feb := Datum.nr ⟨2026, 2, 1⟩; let later := Datum.nr ⟨2027, 6, 1⟩; let a : Huurachterblijver := { overleden := o }
    art7_268_opzegging o feb true = none ∧ art7_268_opzegging o (o - 1) true = none ∧ art7_268_opzegging o o true = some (Datum.nr ⟨2026, 5, 1⟩) ∧ a.voortgezet feb = false ∧ a.voortgezet (o - 1) = false ∧ a.voortgezet o = true ∧
    Huurachterblijver.voortgezet { a with gevorderd := some feb } later = false ∧ Huurachterblijver.voortgezet { a with gevorderd := some (o - 1) } later = false ∧ Huurachterblijver.voortgezet { a with gevorderd := some o } later = true := by decide +kernel

/-- **Ook een kind dat aan alle eisen voldoet, kan verliezen** (art. 7:268 lid 2 en 3): de rechter mag ook om een andere reden afwijzen. Bij het verzoek om medehuur kan hij dat niet: daar noemt de wet de enige redenen ("slechts", art. 7:267 lid 3). -/
theorem art7_268_andersAfgewezen : let o := Datum.nr ⟨2026, 3, 1⟩; let later := Datum.nr ⟨2027, 6, 1⟩; let a : Huurachterblijver := { overleden := o, gevorderd := some (Datum.nr ⟨2026, 9, 1⟩), beslist := some later, andersAfgewezen := true }
    a.afwijzen = false ∧ a.voortgezet later = false ∧ a.voortgezet (later - 1) = true ∧ Huurachterblijver.voortgezet { a with andersAfgewezen := false } later = true := by decide +kernel

/-- Art. 7:268 lid 5: wat iemand betaalt die ten onrechte bleef: de huur over de tijd dat hij er woonde. Bij meer personen is ieder hoofdelijk aansprakelijk. -/
@[artikel "7:268" 5]
def art7_268_tenOnrechte (huurPerMaand maanden personen : Nat) : Nat × Nat := VerdelingAansprakelijkheid.hoofdelijk.teVorderen (huurPerMaand * maanden) personen

/-- Art. 7:268 lid 6: wanneer de huur eindigt als niemand haar voortzet: aan het eind van de tweede maand na het overlijden. De erfgenamen kunnen haar aan het eind van de eerste maand laten eindigen (`opgezegd`). -/
@[artikel "7:268" 6]
def art7_268_einde (overleden : Dag) (opgezegd : Bool) : Dag := eersteVanMaandNa overleden (if opgezegd then 2 else 3) - 1

/-- Art. 7:268 lid 6: kan deze nabestaande de huur eerder laten eindigen? Bij een wettelijke verdeling (art. 4:13) de partner, anders de erfgenamen. -/
@[artikel "7:268" 6]
def Huurdersnalatenschap.magEerderEindigen (n : Huurdersnalatenschap) (wie : Huurnabestaande) : Bool := if n.wettelijkVerdeeld then wie == .partner else wie == .erfgenamen

vereist Woningwet art "54d" lid 1 voor art7_268_einde omdat "bij een woningcorporatie zet een ouderloze bewoner van 16 tot 28 jaar de huur voort"

/-- **Overlijdt een alleenwonende huurder op 10 maart, dan loopt de huur tot en met 31 mei, of tot en met 30 april als de kinderen dat willen.** Wie intussen zonder recht blijft wonen, betaalt gewoon huur. -/
theorem art7_268_alleen (h m p : Nat) : let o := Datum.nr ⟨2026, 3, 10⟩
    art7_268_einde o false = Datum.nr ⟨2026, 5, 31⟩ ∧ art7_268_einde o true = Datum.nr ⟨2026, 4, 30⟩ ∧ art7_268_tenOnrechte h m p = (h * m, 1) ∧
    Huurdersnalatenschap.magEerderEindigen { overleden := o, erfgenamen := 2, ervendeKinderen := 2 } .erfgenamen = true ∧ Huurdersnalatenschap.magEerderEindigen { overleden := o, erfgenamen := 3, partnerErft := true, ervendeKinderen := 2 } .erfgenamen = false ∧
    Huurdersnalatenschap.magEerderEindigen { overleden := o, erfgenamen := 3, partnerErft := true, ervendeKinderen := 2 } .partner = true := by
  refine ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Art. 7:268a lid 1: geldt art. 7:268 voor deze huur? Alleen waar afdeling 5 geldt, dus niet bij een vakantiehuis (art. 7:232 lid 2). En niet voor een ligplaats waarvan de huurder eigenaar van de boot was: dan gaat de huur met de boot naar de erfgenamen (art. 7:229). -/
@[artikel "7:268a" 1, artikel "7:232" 2]
def art7_268_vanToepassing (h : Woonhuur) (eigenaarVanBoot : Bool) : Bool := h.afdeling5 && !(h.object == .ligplaats && eigenaarVanBoot)

/-- De bepalingen over het overlijden van de huurder waarvan de afwijking is geregeld (art. 7:268 lid 7 en 8 en 7:268a lid 2). -/
@[artikel "7:268" 7, artikel "7:268" 8, artikel "7:268a" 2]
inductive Overlijdensbepaling where
  /-- Art. 7:268. -/
  | voortzetting
  /-- Art. 7:229 lid 1 en 3: de huur eindigt niet, en de verhuurder werkt mee aan toedeling. -/
  | doodEindigtNiet
  /-- Art. 7:268a lid 1 zelf: art. 7:268 geldt niet voor de ligplaats van een eigen boot. -/
  | ligplaatsuitzondering
  deriving DecidableEq, Repr

/-- Art. 7:268 lid 7 en 8 en 7:268a lid 2: hoe dwingend dat bij woonruimte is. `ligplaatsMetEigenBoot`: het geval van art. 7:268a. Daar mogen partijen de erfgenamen wel meer geven dan art. 7:229 en 7:268a. Een bepaling die in het geval niet geldt, dwingt ook niet: art. 7:268 niet bij een eigen boot, en art. 7:268a niet daarbuiten. -/
@[artikel "7:268" 7, artikel "7:268" 8, artikel "7:268a" 2]
def Overlijdensbepaling.dwang (o : Overlijdensbepaling) (ligplaatsMetEigenBoot : Bool) : Huurdwang := match o with
  | .voortzetting => if ligplaatsMetEigenBoot then .regelend else .halfdwingend
  | .ligplaatsuitzondering => if ligplaatsMetEigenBoot then .halfdwingend else .regelend
  | .doodEindigtNiet => if ligplaatsMetEigenBoot then .halfdwingend else .dwingend

/-- **De kinderen erven de woonboot mét de ligplaats.** Bij een gewone woning eindigt de huur, tenzij er iemand bij de huurder woonde. "Bij overlijden eindigt de huur" is in een woonruimtecontract altijd aantastbaar. -/
theorem art7_268a_woonboot (b : Bool) (d : Dag) : let h (v : Verhuurobject) : Woonhuur := { object := v, ingegaan := d }
    art7_268_vanToepassing (h .ligplaats) true = false ∧ art7_268_vanToepassing (h .ligplaats) false = true ∧ art7_268_vanToepassing (h .standplaats) b = true ∧ art7_268_vanToepassing (h voorbeeldKantoor) b = false ∧
    (Overlijdensbepaling.doodEindigtNiet.dwang false).beding false = .nietig ∧ (Overlijdensbepaling.doodEindigtNiet.dwang true).beding true = .vernietigbaar ∧ (Overlijdensbepaling.doodEindigtNiet.dwang true).beding false = .geldig ∧ (Overlijdensbepaling.voortzetting.dwang false).beding true = .vernietigbaar := by
  cases b <;> exact ⟨rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

/-- **Wie bij de huurder van een vakantiehuis was, kan er na diens overlijden niet blijven wonen** (art. 7:232 lid 2 met 7:268). -/
theorem art7_268_vakantiehuis (d : Dag) (b : Bool) : art7_268_vanToepassing { object := voorbeeldHuis, ingegaan := d, naarAardKort := true } b = false ∧ art7_268_vanToepassing { object := voorbeeldHuis, ingegaan := d } b = true := by cases b <;> exact ⟨rfl, rfl⟩

/-- **"De ligplaats gaat niet naar de erfgenamen maar naar wie er woont" kunnen de erfgenamen van een booteigenaar vernietigen** (art. 7:268a lid 2). Een beding dat hun meer geeft, is geldig. -/
theorem art7_268a_lid2_beding : (Overlijdensbepaling.ligplaatsuitzondering.dwang true).beding true = .vernietigbaar ∧ (Overlijdensbepaling.ligplaatsuitzondering.dwang true).beding false = .geldig ∧ Overlijdensbepaling.ligplaatsuitzondering.dwang false = .regelend ∧ Overlijdensbepaling.voortzetting.dwang true = .regelend := by decide

/-! ## Onderhuur (art. 7:269) -/

/-- Onderhuur van woonruimte bij het einde van de hoofdhuur (art. 7:269 lid 1). -/
@[artikel "7:269" 1]
structure Onderhuur where
  object : Verhuurobject := voorbeeldHuis
  /-- De onderhuurder heeft er zijn hoofdverblijf. -/
  hoofdverblijf : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:269 lid 1: zet de hoofdverhuurder de onderhuur voort? Alleen bij een zelfstandige woning waar de onderhuurder woont. -/
@[artikel "7:269" 1]
def Onderhuur.voortgezet (o : Onderhuur) : Bool := o.object.zelfstandigeWoning && o.hoofdverblijf

/-- Waarom de hoofdverhuurder toch van de onderhuurder af wil (art. 7:269 lid 2). -/
@[artikel "7:269" 2]
inductive Onderhuurgrond where
  /-- a: te weinig financiële waarborg. -/
  | financieel
  /-- b: de onderhuur was kennelijk bedoeld om de onderhuurder huurder te maken. -/
  | schijnconstructie
  /-- c: naar redelijkheid en billijkheid niet van hem te vergen, gelet op vergelijkbare huren en de geëindigde huur. -/
  | nietTeVergen
  /-- d: een huisvestingsvergunning ontbreekt. -/
  | vergunning (s : Huisvestingswet2014.Vergunningstelsel)
  /-- Bijvoorbeeld: hij wil de woning leeg verkopen. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 7:269 lid 2: kan de rechter de voortgezette onderhuur laten eindigen? De vordering moet binnen zes maanden na de voortzetting komen, en niet ervoor. -/
@[artikel "7:269" 2]
def Onderhuurgrond.eindigt (g : Onderhuurgrond) (voortgezetOp gevorderd : Dag) : Bool := decide (voortgezetOp ≤ gevorderd) && decide (gevorderd ≤ termijnEindeMaanden voortgezetOp 6) && match g with
  | .financieel | .schijnconstructie | .nietTeVergen => true
  | .vergunning s => !s.magBewonen
  | .anders => false

/-- **De onderhuurder van een heel huis blijft zitten als de huurder vertrekt, de kamerhuurder niet.** De verhuurder heeft een half jaar om de wet te vinden die hem helpt; daarna is het een gewone huurder. -/
theorem art7_269_onderhuurder (g : Onderhuurgrond) : let v := Datum.nr ⟨2026, 3, 1⟩; let half := Datum.nr ⟨2026, 9, 1⟩
    ({} : Onderhuur).voortgezet = true ∧ ({ object := voorbeeldKamer } : Onderhuur).voortgezet = false ∧ ({ hoofdverblijf := false } : Onderhuur).voortgezet = false ∧ Onderhuurgrond.financieel.eindigt v half = true ∧ Onderhuurgrond.schijnconstructie.eindigt v half = true ∧
    Onderhuurgrond.nietTeVergen.eindigt v half = true ∧ Onderhuurgrond.anders.eindigt v half = false ∧ (Onderhuurgrond.vergunning { aangewezen := true }).eindigt v half = true ∧ (Onderhuurgrond.vergunning {}).eindigt v half = false ∧ g.eindigt v (half + 1) = false := by
  have h : decide (Datum.nr ⟨2026, 9, 1⟩ + 1 ≤ termijnEindeMaanden (Datum.nr ⟨2026, 3, 1⟩) 6) = false := by decide +kernel
  refine ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [Onderhuurgrond.eindigt, h, Bool.and_false, Bool.false_and]

/-- **Kreeg de verhuurder de onderhuurder op 28 februari, dan kan hij tot en met 31 augustus naar de rechter** (art. 7:269 lid 2). -/
theorem art7_269_eindeFebruari : let f := Datum.nr ⟨2026, 2, 28⟩; let aug := Datum.nr ⟨2026, 8, 31⟩
    Onderhuurgrond.financieel.eindigt f aug = true ∧ Onderhuurgrond.financieel.eindigt f (aug + 1) = false := by decide +kernel

/-- **Voordat hij de onderhuur voortzet, heeft de verhuurder niets te vorderen** (art. 7:269 lid 2). Voortgezet op 1 maart 2026: een vordering van 1 februari komt te vroeg. -/
theorem art7_269_teVroeg : let v := Datum.nr ⟨2026, 3, 1⟩
    Onderhuurgrond.financieel.eindigt v (Datum.nr ⟨2026, 2, 1⟩) = false ∧ Onderhuurgrond.financieel.eindigt v (v - 1) = false ∧ Onderhuurgrond.financieel.eindigt v v = true := by decide +kernel

/-! ## Wie blijft, moet het melden (art. 7:269 lid 3 en 7:270a) -/

/-- Op welke grond iemand de huur voortzet. -/
@[artikel "7:269" 3, artikel "7:270a"]
inductive Voortzettingsgrond where
  /-- Art. 7:266. -/
  | echtgenoot
  /-- Art. 7:267. -/
  | medehuurder
  /-- Art. 7:268. -/
  | naOverlijden
  /-- Art. 7:269. -/
  | onderhuurder
  deriving DecidableEq, Repr

/-- Art. 7:270a: moet wie voortzet, dat aan de verhuurder melden? Art. 7:267 ontbreekt in de opsomming. -/
@[artikel "7:270a"]
def Voortzettingsgrond.melden (g : Voortzettingsgrond) : Bool := g != .medehuurder

/-- Art. 7:269 lid 3: wordt hij ook onderverhuurder van een onderhuurder die er al zat? -/
@[artikel "7:269" 3]
def Voortzettingsgrond.wordtOnderverhuurder (g : Voortzettingsgrond) : Bool := g != .onderhuurder

/-- **Een weduwe die in het huis blijft, neemt ook de kamerhuurder over en moet het de verhuurder laten weten.** Wie op verzoek medehuurder was, hoeft niets te melden: de verhuurder kent hem al. -/
theorem art7_270a_weduwe : Voortzettingsgrond.echtgenoot.melden = true ∧ Voortzettingsgrond.naOverlijden.melden = true ∧ Voortzettingsgrond.onderhuurder.melden = true ∧ Voortzettingsgrond.medehuurder.melden = false ∧
    Voortzettingsgrond.naOverlijden.wordtOnderverhuurder = true ∧ Voortzettingsgrond.medehuurder.wordtOnderverhuurder = true ∧ Voortzettingsgrond.echtgenoot.wordtOnderverhuurder = true ∧ Voortzettingsgrond.onderhuurder.wordtOnderverhuurder = false := by decide

/-! ## Een ander in de plaats stellen (art. 7:270, 7:270b en 7:307) -/

/-- Waarom de huurder een ander als huurder in zijn plaats wil stellen. -/
@[artikel "7:270" 1, artikel "7:270b" 1, artikel "7:307" 1]
inductive Plaatsvervanging where
  /-- Art. 7:270: woningruil, met wat er over de huisvestingsvergunning van de nieuwe huurder bekend is. -/
  | woningruil (s : Huisvestingswet2014.Vergunningstelsel)
  /-- Art. 7:270b: verkoop van de boot op een gehuurde ligplaats. `eigenaar`: de huurder is er eigenaar van. -/
  | verkoopBoot (eigenaar : Bool)
  /-- Art. 7:307: overdracht van het bedrijf dat de huurder of een ander in het gehuurde uitoefent. `behoorlijkeBedrijfsvoering`: de opvolger biedt daarvoor genoeg waarborg. -/
  | bedrijfsoverdracht (behoorlijkeBedrijfsvoering : Bool)
  deriving DecidableEq, Repr

/-- Een vordering tot machtiging (art. 7:270, 7:270b en 7:307). -/
@[artikel "7:270" 2, artikel "7:270b" 2, artikel "7:307" 2]
structure Indeplaatsstelling where
  reden : Plaatsvervanging
  /-- Een zwaarwichtig belang van de huurder; bij een bedrijf ook van de ander die het uitoefent. -/
  zwaarwichtigBelang : Bool := true
  /-- De opvolger biedt genoeg waarborg dat hij de huur nakomt. -/
  waarborgNakoming : Bool := true
  /-- De overige omstandigheden pleiten ervoor. -/
  omstandigheden : Bool := true
  deriving DecidableEq, Repr

/-- Kan de rechter de huurder machtigen? Zonder zwaarwichtig belang of waarborg nooit; anders beslist hij naar de omstandigheden. Hij kan voorwaarden stellen. -/
@[artikel "7:270" 1, artikel "7:270" 2, artikel "7:270b" 1, artikel "7:270b" 2, artikel "7:307" 1, artikel "7:307" 2]
def Indeplaatsstelling.toewijsbaar (i : Indeplaatsstelling) : Bool := i.zwaarwichtigBelang && i.waarborgNakoming && i.omstandigheden && match i.reden with
  | .woningruil s => s.magBewonen
  | .verkoopBoot eigenaar => eigenaar
  | .bedrijfsoverdracht goed => goed

/-- Wat de rechter aan de machtiging kan verbinden (art. 7:270 lid 2, 7:270b lid 2 en 7:307 lid 3): de opvolger wordt huurder als aan de voorwaarde is voldaan. -/
@[artikel "7:270" 2, artikel "7:270b" 2, artikel "7:307" 3]
def Indeplaatsstelling.nieuweHuurder (i : Indeplaatsstelling) (voorwaardeVervuld : Option Bool) : Bool := i.toewijsbaar && voorwaardeVervuld.getD true

/-- **Een bakker kan zijn winkel met huurcontract verkopen en een schipper zijn ligplaats, als er een goede reden is.** De verhuurder houdt dat alleen tegen als de opvolger de huur niet kan betalen of het bedrijf niet kan leiden. Ruilen in een stad met woonruimteverdeling vraagt een vergunning voor
de nieuwe huurder. -/
theorem art7_307_bakker (i : Indeplaatsstelling) (v : Option Bool) : Indeplaatsstelling.toewijsbaar { reden := .bedrijfsoverdracht true } = true ∧ Indeplaatsstelling.toewijsbaar { reden := .bedrijfsoverdracht false } = false ∧ Indeplaatsstelling.toewijsbaar { reden := .verkoopBoot true } = true ∧
    Indeplaatsstelling.toewijsbaar { reden := .verkoopBoot false } = false ∧ Indeplaatsstelling.toewijsbaar { reden := .woningruil { aangewezen := true } } = false ∧ Indeplaatsstelling.toewijsbaar { reden := .woningruil { aangewezen := true, vergunning := true } } = true ∧
    Indeplaatsstelling.nieuweHuurder { i with zwaarwichtigBelang := false } v = false ∧ Indeplaatsstelling.nieuweHuurder { i with waarborgNakoming := false } v = false ∧ Indeplaatsstelling.nieuweHuurder { i with omstandigheden := false } v = false ∧
    Indeplaatsstelling.nieuweHuurder { reden := .verkoopBoot true } none = true ∧ Indeplaatsstelling.nieuweHuurder { reden := .verkoopBoot true } (some false) = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, by decide, by decide⟩ <;> simp [Indeplaatsstelling.nieuweHuurder, Indeplaatsstelling.toewijsbaar]

/-- Art. 7:270 lid 3 en 7:270b lid 3: van deze rechten kan niet ten nadele van de huurder worden afgeweken. Voor bedrijfsruimte zegt art. 7:291 dat, zie `HuurBedrijfsruimte.lean`. -/
@[artikel "7:270" 3, artikel "7:270b" 3]
def art7_270_dwang : Huurdwang := .halfdwingend

/-- **"Woningruil is uitgesloten" kan de huurder vernietigen.** -/
theorem art7_270_uitgesloten : art7_270_dwang.beding true = .vernietigbaar ∧ art7_270_dwang.beding false = .geldig := by decide

end Wetgeving.BurgerlijkWetboek
