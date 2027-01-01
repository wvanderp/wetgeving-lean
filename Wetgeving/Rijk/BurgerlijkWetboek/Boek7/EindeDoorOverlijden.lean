import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Afstamming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.WettelijkeVerdeling
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidZiekteloon
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Opzegtermijnen

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: de dood van de werknemer of de werkgever (art. 7:674 en 7:675)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Wie de nagelaten betrekkingen zijn, volgt uit de stamboom en de huwelijken van Boek 1. Personen zijn genummerd. Bedragen van de uitkering zijn in delen van een cent (`loonnoemer`).

**Lezingen.**
1. *Tot en met één maand na de dag van het overlijden (7:674 lid 2).* De wet noemt zelf de laatste dag: dezelfde dag van de volgende maand, of de laatste dag als die maand korter is. Na 30 april loopt de periode tot en met 30 mei, na 28 februari tot en met 28 maart.
   Andere lezing: een hele maand vanaf de dag na het overlijden, geteld als andere termijnen in maanden (`termijnEindeMaanden`), dus na 30 april tot en met 31 mei.
   Over de dag van het overlijden zelf is gewoon loon verschuldigd. Loon over een deel van een maand gaat naar kalenderdagen, zoals in `Opzegtermijnen.lean`.
2. *Ongehuwd (7:674 lid 3).* Wie een geregistreerd partnerschap heeft, is niet "ongehuwd": de eerste zin stelt partners en echtgenoten gelijk. Wie nog getrouwd is maar duurzaam gescheiden leeft, is ook niet ongehuwd. Zijn nieuwe partner kan dan alleen als lid van het gezinsverband aan de beurt komen.
   Andere lezing: de geregistreerde partner is wel ongehuwd, want de wet noemt alleen het huwelijk.
3. *Minderjarige kinderen (7:674 lid 3).* De eigen kinderen van de werknemer, niet zijn kleinkinderen of broers, hoewel ook zij in familierechtelijke betrekking tot hem staan (art. 1:197). Ook het kind dat al was verwekt en later levend wordt geboren, telt mee (art. 1:2).
4. *Bij ontstentenis.* Is er iemand in een eerdere rang, dan krijgen de latere rangen niets. Binnen een rang is de uitkering voor hen samen; hoe zij haar verdelen, zegt de wet niet.
5. *Vermindering (7:674 lid 4).* De werkgever "kan" aftrekken en hoeft dat niet. Een levensverzekering of pensioen telt niet mee. Is de andere uitkering hoger, dan is er niets te betalen.
6. *Ten nadele (7:674 lid 6).* Een beding met een lager bedrag kunnen de nagelaten betrekkingen vernietigen (art. 3:40 lid 2), ook als het in een cao staat.
7. *Als ware zij aangegaan voor onbepaalde tijd (7:675).* Dat gaat over het opzeggen. Het contract zelf blijft voor bepaalde tijd: komt zijn laatste dag eerder dan het einde van de opzegtermijn, dan eindigt het dan. Andere lezing: dan loopt het door tot het einde van de opzegtermijn.
8. *Met inachtneming van de artikelen 670 en 672 (7:675).* De opzegverboden gelden met de uitzonderingen van art. 7:670a, en alleen als de erfgenamen of de partner opzeggen. Zij hebben de termijn van de werkgever. Of zij ook toestemming of instemming nodig hebben (art. 7:671), zegt art. 7:675 niet.
9. *Nog niet begonnen (7:675).* Ook een contract dat al is gesloten maar later ingaat, kan worden opgezegd: de wet vraagt niet dat het werk is begonnen.
10. *Eindigt zij volgens de overeenkomst door de dood (7:675).* Dan is de dag van overlijden de laatste, ook als op die dag nog wordt opgezegd.
11. *Onmiddellijk voorafgaande aan het overlijden (7:674 lid 5).* Beslissend is de toestand op de dag voor het overlijden. Andere lezing: die op de dag van het overlijden zelf. De uitkering vervalt alleen als hij zonder art. 7:629 lid 3 wel loon had gehad: wie geen loon meer kreeg omdat de 104 weken om waren, laat zijn nabestaanden wel een uitkering na.
12. *Het loon dat hem laatstelijk rechtens toekwam (7:674 lid 2).* Al het loon, ook wat niet in geld is. Was hij ziek, dan is dat het loon waarop hij bij ziekte recht had, en niet zijn volle loon. Andere lezing: altijd het volle loon.

**Invoer.** Of de werknemer duurzaam gescheiden leefde, met wie hij een huishouding voerde, en het loon per maand, ook als hij ziek was. Of hij door art. 7:629 lid 3 geen loon kreeg, volgt uit `ArbeidZiekteloon.lean`. De Toeslagenwet staat niet in Lean.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Het einde en het tijdvak (art. 7:674 lid 1 en 2) -/

/-- Art. 7:674 lid 1: de overeenkomst na de dood van de werknemer op dag `overleden`. Was zij al geëindigd, dan verandert er niets. -/
@[artikel "7:674" 1]
def Arbeidscontract.naDoodWerknemer (d : Arbeidscontract) (overleden : Dag) : Arbeidscontract := if d.laatsteDag.any (· < overleden) then d else { d with andersGeeindigd := some overleden }

/-- Art. 7:674 lid 2: de laatste dag van de periode "vanaf de dag na overlijden tot en met één maand na de dag van het overlijden". -/
@[artikel "7:674" 2]
def uitkeringstijdvakTot (overleden : Dag) : Dag := Kalender.maandenLater overleden 1

/-- **Door de dood van de werknemer eindigt de overeenkomst diezelfde dag**, ook als het contract nog jaren liep. Een contract dat al was afgelopen, blijft op zijn eigen dag geëindigd. -/
theorem art7_674_lid1 (d : Arbeidscontract) (o : Dag) (h : d.loopt o = true) : (d.naDoodWerknemer o).laatsteDag = some o ∧ (d.naDoodWerknemer o).loopt o = true ∧ (d.naDoodWerknemer o).loopt (o + 1) = false ∧
    (∀ e, d.laatsteDag = some e → d.naDoodWerknemer (e + 1) = d) := by
  simp only [Arbeidscontract.loopt, Bool.and_eq_true, decide_eq_true_eq] at h
  have k : d.laatsteDag.any (· < o) = false := by
    cases l : d.laatsteDag with
    | none => rfl
    | some e => have := h.2; rw [l] at this; simpa [Nat.not_lt] using this
  have n : d.naDoodWerknemer o = { d with andersGeeindigd := some o } := by rw [Arbeidscontract.naDoodWerknemer, k]; rfl
  refine ⟨by rw [n]; rfl, ?_, ?_, fun e l => ?_⟩
  · rw [n]; simp [Arbeidscontract.loopt, Arbeidscontract.laatsteDag, h.1]
  · rw [n]; simp [Arbeidscontract.loopt, Arbeidscontract.laatsteDag, Nat.not_succ_le_self]
  · simp [Arbeidscontract.naDoodWerknemer, l]

/-- **De uitkering loopt tot en met dezelfde dag van de volgende maand.** Na 30 april is dat 30 mei en na 28 februari 28 maart, niet het eind van de maand. Heeft de volgende maand die dag niet, dan is het haar laatste dag. -/
theorem art7_674_lid2_tijdvak : let t (d : Datum) := Kalender.datumVan (uitkeringstijdvakTot d.nr)
    t ⟨2026, 1, 15⟩ = ⟨2026, 2, 15⟩ ∧ t ⟨2026, 1, 30⟩ = ⟨2026, 2, 28⟩ ∧ t ⟨2026, 1, 31⟩ = ⟨2026, 2, 28⟩ ∧ t ⟨2028, 1, 31⟩ = ⟨2028, 2, 29⟩ ∧ t ⟨2026, 2, 28⟩ = ⟨2026, 3, 28⟩ ∧ t ⟨2026, 4, 30⟩ = ⟨2026, 5, 30⟩ ∧ Kalender.datumVan (termijnEindeMaanden (Datum.nr ⟨2026, 4, 30⟩) 1) = ⟨2026, 5, 31⟩ ∧ t ⟨2026, 12, 10⟩ = ⟨2027, 1, 10⟩ := by decide +kernel

/-! ## De nagelaten betrekkingen (art. 7:674 lid 3) -/

/-- Iemand die bij de werknemer woonde. -/
@[artikel "7:674" 3]
structure Nabestaandenhuishouden where
  persoon : Nat
  /-- Zij hadden "hun hoofdverblijf … in dezelfde woning". -/
  zelfdeWoning : Bool := true
  /-- Zij droegen zorg voor elkaar "door middel van het leveren van een bijdrage in de kosten van de huishouding". -/
  bijdrageKosten : Bool := false
  /-- "dan wel op andere wijze in elkaars verzorging voorzien" -/
  andereVerzorging : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:674 lid 3, derde zin: is er "een gezamenlijke huishouding"? -/
@[artikel "7:674" 3]
def Nabestaandenhuishouden.gezamenlijk (h : Nabestaandenhuishouden) : Bool := h.zelfdeWoning && (h.bijdrageKosten || h.andereVerzorging)

/-- De familie en het huishouden van de werknemer, zoals zij vlak voor zijn overlijden waren. -/
@[artikel "7:674" 3]
structure Nabestaandenkring where
  werknemer : Nat
  overleden : Datum
  stamboom : Stamboom := []
  /-- De huwelijken en geregistreerde partnerschappen, van hemzelf en van wie bij hem woonde. Is de ander eerder overleden, dan is de band geëindigd. -/
  banden : List Partnerband := []
  /-- Echtgenoten of partners van wie hij "duurzaam gescheiden leefde". -/
  gescheidenVan : List Nat := []
  huishouden : List Nabestaandenhuishouden := []
  /-- Nog levende personen, met hun geboortedatum en of zij meerderjarig zijn verklaard. -/
  geboren : List (Nat × Datum × Bool) := []
  /-- Met wie hij "in gezinsverband leefde", en of hij "in wiens kosten van bestaan hij grotendeels voorzag". -/
  gezinsverband : List (Nat × Bool) := []
  deriving DecidableEq, Repr

/-- De banden die nog bestaan. -/
@[artikel "7:674" 3]
def Nabestaandenkring.partnersNu (k : Nabestaandenkring) (p : Nat) : List Nat := partnersVan (k.banden.filter (!·.geeindigd)) p

/-- Art. 7:674 lid 3, tweede zin: leefde de werknemer met deze persoon ongehuwd samen? Dat kan niet met een bloedverwant "in de eerste graad". -/
@[artikel "7:674" 3, artikel "1:3" 1]
def Nabestaandenkring.ongehuwdSamen (k : Nabestaandenkring) (h : Nabestaandenhuishouden) : Bool :=
  (k.partnersNu k.werknemer).isEmpty && (k.partnersNu h.persoon).isEmpty && h.gezamenlijk && !(k.stamboom.verwantschap k.werknemer h.persoon).any (·.graad == 1)

/-- De eerste rang: de echtgenoot of geregistreerde partner "van wie de werknemer niet duurzaam gescheiden leefde dan wel degene met wie de werknemer ongehuwd samenleefde". -/
@[artikel "7:674" 3]
def Nabestaandenkring.levenspartners (k : Nabestaandenkring) : List Nat :=
  (k.partnersNu k.werknemer).filter (!k.gescheidenVan.contains ·) ++ (k.huishouden.filter k.ongehuwdSamen).map (·.persoon)

/-- De tweede rang: "de minderjarige kinderen tot wie de overledene in familierechtelijke betrekking stond". -/
@[artikel "7:674" 3, artikel "1:197", artikel "1:233"]
def Nabestaandenkring.minderjarigeKinderen (k : Nabestaandenkring) : List Nat :=
  (k.geboren.filter fun (p, g, v) => k.stamboom.isOuder k.werknemer p && art1_233_minderjarig g k.overleden v).map (·.1)

/-- **Art. 7:674 lid 3**: de nagelaten betrekkingen, in de volgorde van de wet. Een latere rang telt alleen "bij ontstentenis" van de eerdere. -/
@[artikel "7:674" 3]
def Nabestaandenkring.nagelaten (k : Nabestaandenkring) : List Nat :=
  if !k.levenspartners.isEmpty then k.levenspartners else if !k.minderjarigeKinderen.isEmpty then k.minderjarigeKinderen else (k.gezinsverband.filter (·.2)).map (·.1)

/-- **Wie getrouwd is, kan niet ook nog ongehuwd samenleven**, hoe lang hij ook al gescheiden leeft. De echtgenoot en een samenwoner staan dus nooit samen in de eerste rang. -/
theorem art7_674_lid3_nooitBeiden (k : Nabestaandenkring) (p : Nat) (h : p ∈ k.partnersNu k.werknemer) : k.huishouden.filter k.ongehuwdSamen = [] ∧ k.levenspartners = (k.partnersNu k.werknemer).filter (!k.gescheidenVan.contains ·) := by
  have e : (k.partnersNu k.werknemer).isEmpty = false := by
    cases l : k.partnersNu k.werknemer with
    | nil => rw [l] at h; cases h
    | cons _ _ => rfl
  have f : k.huishouden.filter k.ongehuwdSamen = [] := by simp [List.filter_eq_nil_iff, Nabestaandenkring.ongehuwdSamen, e]
  exact ⟨f, by simp [Nabestaandenkring.levenspartners, f]⟩

/-- Werknemer 1, getrouwd met 2. Kind 3 is twaalf, kind 4 volwassen; 5 is het kind van 4. Persoon 6 woont bij hem in. -/
def voorbeeldNabestaanden : Nabestaandenkring :=
  { werknemer := 1, overleden := ⟨2026, 3, 10⟩, stamboom := [⟨1, 3, .geboorte⟩, ⟨1, 4, .erkenning⟩, ⟨4, 5, .geboorte⟩], banden := [{ een := 1, ander := 2 }]
    geboren := [(3, ⟨2014, 1, 1⟩, false), (4, ⟨2000, 1, 1⟩, false), (5, ⟨2025, 1, 1⟩, false)], huishouden := [{ persoon := 6, bijdrageKosten := true }], gezinsverband := [(6, true), (7, false)] }

/-- **Eerst de partner, dan de minderjarige kinderen, dan wie van de werknemer leefde.** Leefde hij duurzaam gescheiden, dan gaat de uitkering naar zijn kind van twaalf en niet naar zijn nieuwe vriendin; zijn er geen minderjarige kinderen, dan krijgt zij haar alleen als hij haar grotendeels onderhield. Was hij al echt gescheiden,
dan gaat de vriendin voor het kind. Het volwassen kind en het kleinkind krijgen niets omdat zij familie zijn; wel als zij in zijn gezin leefden en hij hen grotendeels onderhield, en er niemand in een eerdere rang is. -/
theorem art7_674_lid3_rangorde : let k := voorbeeldNabestaanden; let apart := { k with gescheidenVan := [2] }; let los := { k with banden := [{ een := 1, ander := 2, geeindigd := true }] }; let ouder (k : Nabestaandenkring) := { k with geboren := [(3, ⟨2008, 3, 10⟩, false), (5, ⟨2025, 1, 1⟩, false)] }
    k.nagelaten = [2] ∧ apart.nagelaten = [3] ∧ (ouder apart).nagelaten = [6] ∧ { ouder apart with gezinsverband := [(6, false)] }.nagelaten = [] ∧ { ouder apart with gezinsverband := [] }.nagelaten = [] ∧ { ouder apart with gezinsverband := [(4, true), (5, true)] }.nagelaten = [4, 5] ∧ { apart with gezinsverband := [(4, true)] }.nagelaten = [3] ∧ los.nagelaten = [6] ∧ { los with huishouden := [] }.nagelaten = [3] ∧
    { los with huishouden := [], geboren := [(3, ⟨2008, 3, 11⟩, false)] }.nagelaten = [3] ∧ { los with huishouden := [], geboren := [(3, ⟨2008, 3, 11⟩, true)], gezinsverband := [] }.nagelaten = [] := by decide +kernel

/-- **Samenwonen is pas een gezamenlijke huishouding als twee mensen ook voor elkaar zorgen.** Meebetalen of elkaar verzorgen is genoeg. Een ouder of kind telt niet als partner, een broer of zus wel. Heeft de ander zelf nog een echtgenoot, dan is het geen ongehuwd samenleven. -/
theorem art7_674_lid3_samenleven (woning bijdrage zorg : Bool) : let k : Nabestaandenkring := { werknemer := 1, overleden := ⟨2026, 3, 10⟩, stamboom := [⟨9, 1, .geboorte⟩, ⟨9, 8, .geboorte⟩, ⟨1, 7, .adoptie⟩] }; let s (p : Nat) : Nabestaandenhuishouden := { persoon := p, andereVerzorging := true }
    ({ persoon := 6, zelfdeWoning := woning, bijdrageKosten := bijdrage, andereVerzorging := zorg } : Nabestaandenhuishouden).gezamenlijk = (woning && (bijdrage || zorg)) ∧ k.ongehuwdSamen (s 6) = true ∧ k.ongehuwdSamen (s 9) = false ∧ k.ongehuwdSamen (s 7) = false ∧ k.ongehuwdSamen (s 8) = true ∧
    k.ongehuwdSamen { persoon := 6 } = false ∧ { k with banden := [{ een := 6, ander := 5 }] }.ongehuwdSamen (s 6) = false ∧ { k with banden := [{ een := 6, ander := 5, geeindigd := true }] }.ongehuwdSamen (s 6) = true := by
  refine ⟨rfl, ?_⟩; decide +kernel

/-- **Een kind dat de werknemer niet had erkend, hoort er niet bij, en een kind dat na zijn dood wordt geboren wel.** Een kleinkind staat wel in familierechtelijke betrekking tot hem, maar is niet zijn kind. -/
theorem art7_674_lid3_kinderen : let k (g : Ouderschapsgrond) (d : Datum) : Nabestaandenkring := { werknemer := 1, overleden := ⟨2026, 3, 10⟩, stamboom := [⟨1, 3, g⟩, ⟨3, 5, .geboorte⟩], geboren := [(3, d, false)] }
    (k .alleenBiologisch ⟨2020, 1, 1⟩).nagelaten = [] ∧ (k .adoptie ⟨2020, 1, 1⟩).nagelaten = [3] ∧ (k .geboorte ⟨2026, 8, 1⟩).nagelaten = [3] ∧
    art1_197_familierechtelijkeBetrekking (k .geboorte ⟨2000, 1, 1⟩).stamboom 1 5 = true ∧ { k .geboorte ⟨2000, 1, 1⟩ with geboren := [(5, ⟨2025, 1, 1⟩, false)] }.nagelaten = [] := by decide +kernel

/-! ## De uitkering (art. 7:674 lid 2, 4, 5 en 6) -/

/-- Waartegen een wettelijk voorgeschreven verzekering verzekert. -/
@[artikel "7:674" 4]
inductive Verzekerdrisico where
  | ziekte
  | arbeidsongeschiktheid
  | overlijden
  | ouderdom
  | werkloosheid
  deriving DecidableEq, Repr

/-- Waaruit de nagelaten betrekkingen nog een uitkering krijgen wegens het overlijden. -/
@[artikel "7:674" 4]
inductive Nabestaandenbron where
  /-- "een wettelijk voorgeschreven ziekte- of arbeidsongeschiktheidsverzekering": de Ziektewet. -/
  | ziektewet
  /-- De Wet op de arbeidsongeschiktheidsverzekering. -/
  | wao
  /-- De Wet werk en inkomen naar arbeidsvermogen. -/
  | wia
  /-- Een andere wettelijk voorgeschreven verzekering, met het risico dat zij dekt. -/
  | andereWettelijke (risico : Verzekerdrisico)
  | toeslagenwet
  /-- Iets anders, zoals een levensverzekering of een pensioen. -/
  | ander
  deriving DecidableEq, Repr

vereist Ziektewet art "35" lid 1 voor Nabestaandenbron omdat "art. 7:674 lid 4: de overlijdensuitkering die de werkgever mag aftrekken"
vereist WetOpDeArbeidsongeschiktheidsverzekering art "53" lid 1 voor Nabestaandenbron omdat "art. 7:674 lid 4: de overlijdensuitkering die de werkgever mag aftrekken"
vereist WetWerkEnInkomenNaarArbeidsvermogen art "74" lid 1 voor Nabestaandenbron omdat "art. 7:674 lid 4: de overlijdensuitkering die de werkgever mag aftrekken"

/-- Art. 7:674 lid 4: mag een uitkering uit deze bron worden afgetrokken? -/
@[artikel "7:674" 4]
def Nabestaandenbron.aftrekbaar : Nabestaandenbron → Bool
  | .ziektewet | .wao | .wia | .toeslagenwet => true
  | .andereWettelijke r => r == .ziekte || r == .arbeidsongeschiktheid
  | .ander => false

/-- Art. 7:674 lid 5 met 7:629: had hij op dag `op` "door toepassing van artikel 629 lid 3, geen aanspraak … op loon als bedoeld in artikel 629 lid 1"? Hij had dat loon wel gehad als lid 3 er niet was. -/
@[artikel "7:674" 5, artikel "7:629" 1, artikel "7:629" 3]
def Ziekteverzuim.geenLoonDoorLid3 (z : Ziekteverzuim) (op : Dag) : Bool := !z.recht op && { z with verlies := [] }.recht op

/-- Het overlijden van een werknemer. -/
@[artikel "7:674" 2, artikel "7:674" 4, artikel "7:674" 5]
structure Werknemersoverlijden where
  dienst : Arbeidscontract
  kring : Nabestaandenkring
  /-- "het loon dat de werknemer laatstelijk rechtens toekwam", per maand, per vorm, in centen. Was hij ziek, vul dan het loon in waarop hij volgens art. 7:629 recht had (lezing 12); dat wordt hier niet uitgerekend. -/
  loon : List (Loonvorm × Nat)
  /-- Andere uitkeringen "ter zake van het overlijden" aan de nagelaten betrekkingen, in centen. -/
  uitkeringen : List (Nabestaandenbron × Nat) := []
  /-- Lid 5: zijn ziekteverzuim, als hij vlak voor zijn overlijden ziek was. -/
  verzuim : Option Ziekteverzuim := none
  /-- Lid 5: er "bestaat" geen aanspraak op een uitkering uit een wettelijk voorgeschreven ziekte- of arbeidsongeschiktheidsverzekering. -/
  geenVerzekeringsaanspraak : Bool := false
  /-- Lid 5: dat is "ten gevolge van het toedoen van de werknemer". -/
  doorToedoen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:674 lid 2 en 5: is de werkgever een uitkering verschuldigd? De overeenkomst moet op de dag van het overlijden nog lopen, en er moeten nagelaten betrekkingen zijn. -/
@[artikel "7:674" 2, artikel "7:674" 5]
def Werknemersoverlijden.verschuldigd (w : Werknemersoverlijden) : Bool := w.dienst.loopt w.kring.overleden.nr && !w.kring.nagelaten.isEmpty && !w.verzuim.any (·.geenLoonDoorLid3 (w.kring.overleden.nr - 1)) && !(w.geenVerzekeringsaanspraak && w.doorToedoen)

/-- Art. 7:674 lid 4: wat de werkgever in centen mag aftrekken. -/
@[artikel "7:674" 4]
def Werknemersoverlijden.aftrek (w : Werknemersoverlijden) : Nat := ((w.uitkeringen.filter (·.1.aftrekbaar)).map (·.2)).sum

/-- **Art. 7:674 lid 2, 4 en 5**: de uitkering aan de nagelaten betrekkingen samen, in delen van een cent. `verminderd`: de werkgever maakt gebruik van lid 4. -/
@[artikel "7:674" 2, artikel "7:674" 4, artikel "7:674" 5]
def Werknemersoverlijden.uitkering (w : Werknemersoverlijden) (verminderd : Bool) : Nat :=
  let o := w.kring.overleden.nr
  if w.verschuldigd then geldloonOver (w.loon.map (·.2)).sum (o + 1) (uitkeringstijdvakTot o) - (if verminderd then w.aftrek * loonnoemer else 0) else 0

/-- Art. 7:674 lid 6: van dit artikel kan "niet ten nadele van de nagelaten betrekkingen worden afgeweken". Het nadeel is hier dat van hen, niet dat van de werknemer. -/
@[artikel "7:674" 6]
def art7_674_lid6_dwang : Arbeidsdwang := .nooitTenNadele

/-- De uitkering met een beding erbij. `bedongen`: wat volgens het beding wordt betaald. `vernietigd`: de nagelaten betrekkingen hebben het vernietigd. -/
@[artikel "7:674" 6]
def art7_674_lid6_uitkering (volgensWet bedongen : Nat) (bron : Afspraakbron) (vernietigd : Bool) : Nat :=
  if art7_674_lid6_dwang.beding bron (decide (bedongen < volgensWet)) == .geldig || !vernietigd then bedongen else volgensWet

/-- Een werknemer met een vast contract en een loon van € 3.100, waarvan € 100 in natura, overleden op 31 maart 2026. -/
def voorbeeldOverlijden : Werknemersoverlijden := { dienst := { ingang := Datum.nr ⟨2016, 1, 1⟩ }, kring := { voorbeeldNabestaanden with overleden := ⟨2026, 3, 31⟩ }, loon := [(.geld, 300000), (.ander, 10000)] }

/-- **De partner krijgt een maand loon, ook het deel dat niet in geld was.** Een uitkering van het UWV of een toeslag mag de werkgever aftrekken, een levensverzekering niet. Is de uitkering van het UWV hoger, dan blijft er niets over, maar niemand hoeft terug te betalen. -/
theorem art7_674_lid2_lid4 : let w := voorbeeldOverlijden; let met (u : List (Nabestaandenbron × Nat)) := { w with uitkeringen := u }
    w.uitkering false = 310000 * loonnoemer ∧ w.uitkering true = 310000 * loonnoemer ∧ (met [(.ziektewet, 100000), (.toeslagenwet, 10000), (.ander, 50000)]).uitkering true = 200000 * loonnoemer ∧ (met [(.wao, 100000), (.wia, 10000)]).uitkering true = 200000 * loonnoemer ∧
    (met [(.ziektewet, 100000)]).uitkering false = 310000 * loonnoemer ∧ (met [(.wia, 400000)]).uitkering true = 0 := by decide +kernel

/-- **Elke wettelijk voorgeschreven verzekering tegen ziekte of arbeidsongeschiktheid telt mee**, niet alleen de Ziektewet, de WAO en de WIA. Een wettelijke uitkering wegens overlijden, ouderdom of werkloosheid mag de werkgever niet aftrekken. -/
theorem art7_674_lid4_andereWet (r : Verzekerdrisico) (n : Nat) : ((Nabestaandenbron.andereWettelijke r).aftrekbaar = true ↔ r = .ziekte ∨ r = .arbeidsongeschiktheid) ∧
    { voorbeeldOverlijden with uitkeringen := [(.andereWettelijke .ziekte, n), (.andereWettelijke .overlijden, n)] }.aftrek = n := by
  refine ⟨by cases r <;> decide, ?_⟩
  have a : (Nabestaandenbron.andereWettelijke .ziekte).aftrekbaar = true := rfl
  have b : (Nabestaandenbron.andereWettelijke .overlijden).aftrekbaar = false := rfl
  simp [Werknemersoverlijden.aftrek, a, b, List.filter]

/-- **Er is geen uitkering als het contract al voorbij was, als niemand de werknemer overleeft, of als hij zelf zijn recht op ziekteloon of een uitkering verspeelde.** Op de laatste dag van het contract is zij er nog wel. -/
theorem art7_674_lid5 (w : Werknemersoverlijden) (v : Bool) : (w.verzuim.any (·.geenLoonDoorLid3 (w.kring.overleden.nr - 1)) = true → w.uitkering v = 0) ∧ { w with geenVerzekeringsaanspraak := true, doorToedoen := true }.uitkering v = 0 ∧ (w.kring.nagelaten = [] → w.uitkering v = 0) ∧
    (let tot (d : Datum) := { voorbeeldOverlijden with dienst := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .totEnMet d.nr } }.verschuldigd; tot ⟨2026, 3, 31⟩ = true ∧ tot ⟨2026, 3, 30⟩ = false) ∧
    { voorbeeldOverlijden with geenVerzekeringsaanspraak := true }.verschuldigd = true ∧ { voorbeeldOverlijden with doorToedoen := true }.verschuldigd = true := by
  refine ⟨fun h => by simp [Werknemersoverlijden.uitkering, Werknemersoverlijden.verschuldigd, h], by simp [Werknemersoverlijden.uitkering, Werknemersoverlijden.verschuldigd], fun h => by simp [Werknemersoverlijden.uitkering, Werknemersoverlijden.verschuldigd, h], by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Wie vlak voor zijn overlijden door eigen schuld geen ziekteloon kreeg, laat ook geen uitkering na.** Dat is zo als hij de ziekte met opzet veroorzaakte, en als hij op de dag voor zijn overlijden zonder goede reden passend werk weigerde. Was hij daar een dag eerder mee gestopt, begon hij er pas op de sterfdag mee, had hij een goede reden,
of meldde de werkgever de loonstop te laat (art. 7:629 lid 7), dan is de uitkering er wel. Ook na 104 weken ziekte is zij er: hij had dan geen loon meer, maar niet door lid 3. -/
theorem art7_674_lid5_en_7_629 : let o := Datum.nr ⟨2026, 3, 31⟩; let ziek (van : Datum) (l : List Loonverlies) : Ziekteverzuim := { voorbeeldverzuim with perioden := [{ van := van.nr, totEnMet := o }], verlies := l }
    let u (z : Ziekteverzuim) := { voorbeeldOverlijden with verzuim := some z }.verschuldigd; let kort (l : Loonverlies) := u (ziek ⟨2026, 2, 1⟩ [l]); let weigert (grond : Bool) (van tot : Dag) : Loonverlies := { grond := .passendeArbeid true true false true grond, van := van, totEnMet := tot }
    u (ziek ⟨2026, 2, 1⟩ []) = true ∧ kort { grond := .opzet } = false ∧ kort { grond := .opzet, onverwijldGemeld := false } = true ∧ kort (weigert false (o - 20) (o - 1)) = false ∧ kort (weigert false (o - 20) (o - 2)) = true ∧ kort (weigert false o o) = true ∧ kort (weigert true (o - 20) o) = true ∧
    (ziek ⟨2024, 1, 1⟩ []).recht (o - 1) = false ∧ u (ziek ⟨2024, 1, 1⟩ []) = true := by decide +kernel

/-- **Minder dan een maand loon afspreken houdt geen stand, ook niet in een cao; meer mag altijd.** Zolang niemand het beding vernietigt, geldt het. -/
theorem art7_674_lid6 (wet bedongen : Nat) (bron : Afspraakbron) : art7_674_lid6_uitkering wet bedongen bron true = max wet bedongen ∧ art7_674_lid6_uitkering wet bedongen bron false = bedongen ∧
    (bedongen < wet → art7_674_lid6_dwang.beding bron (decide (bedongen < wet)) = .vernietigbaar) := by
  have n : art7_674_lid6_dwang.beding bron true = .vernietigbaar := by cases bron <;> decide
  have v : art7_674_lid6_dwang.beding bron false = .geldig := by cases bron <;> decide
  refine ⟨?_, by simp [art7_674_lid6_uitkering], fun h => by simp [h, n]⟩
  by_cases h : bedongen < wet
  · have g : ((Geldigheid.vernietigbaar == .geldig) || !true) = false := rfl
    simp only [art7_674_lid6_uitkering, h, decide_true, n, g]; exact (Nat.max_eq_left (Nat.le_of_lt h)).symm
  · simp only [art7_674_lid6_uitkering, h, decide_false, v]; exact (Nat.max_eq_right (Nat.not_lt.1 h)).symm

/-! ## De dood van de werkgever (art. 7:675) -/

/-- Wie na de dood van de werkgever wil opzeggen. -/
@[artikel "7:675"]
inductive Sterfopzegger where
  /-- De erfgenamen van de werkgever. -/
  | erfgenamen
  /-- "zijn echtgenoot of geregistreerde partner" -/
  | partnerVanWerkgever
  | werknemer
  deriving DecidableEq, Repr

/-- Met de termijn van welke partij wordt opgezegd. -/
@[artikel "7:675", artikel "7:672" 2, artikel "7:672" 4]
def Sterfopzegger.alsPartij : Sterfopzegger → Arbeidspartij
  | .erfgenamen | .partnerVanWerkgever => .werkgever
  | .werknemer => .werknemer

/-- De dood van een werkgever. -/
@[artikel "7:675", artikel "4:13" 1]
structure Werkgeversoverlijden where
  overleden : Dag
  /-- "uit de overeenkomst" vloeit voort dat zij door zijn dood wel eindigt. -/
  eindigtVolgensOvereenkomst : Bool := false
  /-- Zijn echtgenoot of geregistreerde partner is erfgenaam. -/
  echtgenootErft : Bool := false
  relatie : Relatie := .gehuwd
  /-- Hoeveel kinderen erven (art. 4:13 lid 1). -/
  ervendeKinderen : Nat := 0
  /-- Zijn testament verklaart de wettelijke verdeling niet van toepassing. -/
  verdelingUitgesloten : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:675, eerste zin: de overeenkomst na de dood van de werkgever. Vloeit het uit de overeenkomst voort, dan eindigt zij op die dag, tenzij haar einde al eerder vaststond. Een contract waarvan de tijd om is maar dat nog moest worden opgezegd, loopt nog. -/
@[artikel "7:675", artikel "7:667" 2]
def Eindegeval.naDoodWerkgever (e : Eindegeval) (w : Werkgeversoverlijden) : Eindegeval := if w.eindigtVolgensOvereenkomst && !e.vaststaandEinde.any (· < w.overleden) then { e with dienst := { e.dienst with andersGeeindigd := some w.overleden } } else e

/-- Art. 7:675, tweede en derde zin: wie kan opzeggen? De werknemer altijd; van de andere kant de erfgenamen, of de echtgenoot of partner als de nalatenschap "ingevolge artikel 13 van Boek 4 wordt verdeeld". -/
@[artikel "7:675", artikel "4:13" 1]
def Werkgeversoverlijden.bevoegden (w : Werkgeversoverlijden) : List Sterfopzegger :=
  [.werknemer, if art4_13_vanToepassing w.echtgenootErft w.relatie w.ervendeKinderen w.verdelingUitgesloten then .partnerVanWerkgever else .erfgenamen]

/-- Art. 7:675: een opzegging van een contract voor bepaalde tijd "als ware zij aangegaan voor onbepaalde tijd": ieder kan tussentijds opzeggen met de termijn van art. 7:672. -/
@[artikel "7:675", artikel "7:667" 3]
def Opzegtermijngeval.alsOnbepaald (g : Opzegtermijngeval) : Opzegtermijngeval :=
  let e := g.duurMetAow.geval g.op
  let d := { e.dienst with tussentijds := [.werkgever, .werknemer] }
  if e.dienst.bepaaldeTijd then { g with duur := { g.duur with einde := { e with dienst := d }, keten := (g.duurMetAow.opDag g.op).keten.map fun k => { k with laatste := { k.laatste with dienst := d } } } } else g

/-- Art. 7:675: kan deze opzegger op dag `g.op` opzeggen, en wat is dan de laatste dag? `none`: hij is niet bevoegd, een opzegverbod van art. 7:670 staat in de weg, of de overeenkomst is al geëindigd. Is de tijd om maar was opzegging nodig, dan is zij dat niet. Zij hoeft nog niet te zijn ingegaan. Het verbod bindt alleen de kant van de werkgever. Eindigt zij door de dood zelf, dan is er geen later einde. -/
@[artikel "7:675", artikel "7:670" 1, artikel "7:672" 1]
def Werkgeversoverlijden.eindeNaOpzegging (w : Werkgeversoverlijden) (door : Sterfopzegger) (g : Opzegtermijngeval) (geval : Opzeggeval) (feiten : Opzegfeiten) : Option Dag :=
  let n := (g.duurMetAow.geval g.op).naDoodWerkgever w
  if w.bevoegden.contains door && decide (w.overleden ≤ g.op) && n.vaststaandEinde.all (g.op ≤ ·) && (door == .werknemer || (Opzeggeval.resterend { geval with op := g.op } feiten).isEmpty) then
    (Opzegtermijngeval.alsOnbepaald { g with door := door.alsPartij }).regelmatigEinde.map fun e => n.dienst.andersGeeindigd.elim e (min e)
  else none

/-- **De dood van de werkgever beëindigt de arbeidsovereenkomst niet**, tenzij dat is afgesproken, zoals bij een verpleegster aan huis. Dan is de dag van zijn dood de laatste. Was de overeenkomst al afgelopen, dan verandert er niets. -/
theorem art7_675_eindigtNiet (d : Eindegeval) (w : Werkgeversoverlijden) : (w.eindigtVolgensOvereenkomst = false → d.naDoodWerkgever w = d) ∧
    (w.eindigtVolgensOvereenkomst = true → d.vaststaandEinde.any (· < w.overleden) = false → (d.naDoodWerkgever w).dienst.laatsteDag = some w.overleden) ∧ (d.vaststaandEinde.any (· < w.overleden) = true → d.naDoodWerkgever w = d) := by
  refine ⟨fun h => by simp [Eindegeval.naDoodWerkgever, h], fun h k => ?_, fun k => by simp only [Eindegeval.naDoodWerkgever, k]; simp⟩
  have n : d.naDoodWerkgever w = { d with dienst := { d.dienst with andersGeeindigd := some w.overleden } } := by rw [Eindegeval.naDoodWerkgever, h, k]; rfl
  rw [n]; rfl

/-- **Krijgt de weduwe de hele nalatenschap volgens de wettelijke verdeling, dan beslist zij alleen over het personeel.** Zonder kinderen, of als het testament de verdeling uitsluit, beslissen de erfgenamen. Art. 7:438 verdeelt de bevoegdheid bij agentuur op dezelfde manier. -/
theorem art7_675_bevoegden (w : Werkgeversoverlijden) : .werknemer ∈ w.bevoegden ∧ (.partnerVanWerkgever ∈ w.bevoegden ↔ .erfgenamen ∉ w.bevoegden) ∧
    (.partnerVanWerkgever ∈ w.bevoegden ↔ .partnerVanPrincipaal ∈ art7_438_lid2_bevoegden w.echtgenootErft w.relatie w.ervendeKinderen w.verdelingUitgesloten) ∧
    (let w : Werkgeversoverlijden := { overleden := 0, echtgenootErft := true, ervendeKinderen := 1 }; w.bevoegden = [.werknemer, .partnerVanWerkgever] ∧ { w with ervendeKinderen := 0 }.bevoegden = [.werknemer, .erfgenamen] ∧ { w with verdelingUitgesloten := true }.bevoegden = [.werknemer, .erfgenamen]) := by
  refine ⟨by simp [Werkgeversoverlijden.bevoegden], ?_, ?_, by decide⟩ <;> cases h : art4_13_vanToepassing w.echtgenootErft w.relatie w.ervendeKinderen w.verdelingUitgesloten <;> simp [Werkgeversoverlijden.bevoegden, art7_438_lid2_bevoegden, h]

/-- **Na de dood van de werkgever zit niemand nog jaren aan een tijdelijk contract vast.** Het contract loopt van 2020 tot en met 2029 en kan niet tussentijds worden opgezegd. De werkgever overlijdt op 1 maart 2026. Zegt de werknemer op 15 maart op, dan is hij op 30 april vrij; de erfgenamen hebben na ruim zes jaar twee maanden nodig, dus tot en met 31 mei.
Is de werknemer ziek, dan kunnen zij niet opzeggen en hij wel. De weduwe kan hier niet opzeggen, en voor de dood van de werkgever kan niemand het. Eindigt het contract eerder, dan blijft die dag gelden. -/
theorem art7_675_bepaaldeTijd : let w : Werkgeversoverlijden := { overleden := Datum.nr ⟨2026, 3, 1⟩ }; let op := Datum.nr ⟨2026, 3, 15⟩
    let g (laatste : Datum) : Opzegtermijngeval := { op := op, door := .werknemer, duur := { einde := { dienst := { ingang := Datum.nr ⟨2020, 1, 1⟩, duur := .totEnMet laatste.nr } } } }; let lang := g ⟨2029, 12, 31⟩
    let e (p : Sterfopzegger) (g : Opzegtermijngeval) (f : Opzegfeiten) := (w.eindeNaOpzegging p g { op := op } f).map Kalender.datumVan; let ziek : Opzegfeiten := { ziekte := voorbeeldZiek ⟨2026, 2, 1⟩ }
    e .werknemer lang {} = some ⟨2026, 4, 30⟩ ∧ e .erfgenamen lang {} = some ⟨2026, 5, 31⟩ ∧ e .partnerVanWerkgever lang {} = none ∧ e .erfgenamen lang ziek = none ∧ e .werknemer lang ziek = some ⟨2026, 4, 30⟩ ∧ lang.regelmatigEinde = some (Datum.nr ⟨2029, 12, 31⟩) ∧
    e .erfgenamen (g ⟨2026, 5, 10⟩) {} = some ⟨2026, 5, 10⟩ ∧ e .werknemer (g ⟨2026, 3, 14⟩) {} = none ∧ e .werknemer { lang with op := Datum.nr ⟨2026, 2, 28⟩ } {} = none ∧ e .werknemer { lang with op := Datum.nr ⟨2026, 3, 1⟩ } {} = some ⟨2026, 4, 30⟩ ∧
    ({ w with eindigtVolgensOvereenkomst := true }.eindeNaOpzegging .werknemer lang { op := op } {}) = none := by decide +kernel

/-- **Eindigt het contract volgens afspraak door de dood van de werkgever, dan verlengt een opzegging op die dag het niet.** De dag van overlijden blijft de laatste, voor alle opzeggers en bij elk contract. -/
theorem art7_675_opSterfdag (w : Werkgeversoverlijden) (door : Sterfopzegger) (g : Opzegtermijngeval) (geval : Opzeggeval) (f : Opzegfeiten) (e : Dag) (h : w.eindigtVolgensOvereenkomst = true) (k : w.eindeNaOpzegging door g geval f = some e) : e ≤ w.overleden := by
  simp only [Werkgeversoverlijden.eindeNaOpzegging] at k
  split at k
  · rename_i c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    have l := c.1.2
    have o := c.1.1.2
    cases u : (g.duurMetAow.geval g.op).vaststaandEinde.any (· < w.overleden) with
    | true =>
      have n := (art7_675_eindigtNiet (g.duurMetAow.geval g.op) w).2.2 u
      rw [n] at l
      cases d : (g.duurMetAow.geval g.op).vaststaandEinde with
      | none => rw [d] at u; cases u
      | some x => rw [d] at u l; simp only [Option.any_some, Option.all_some, decide_eq_true_eq] at u l; exact absurd (Nat.lt_of_lt_of_le u o) (Nat.not_lt.2 l)
    | false =>
      have n : (g.duurMetAow.geval g.op).naDoodWerkgever w = { g.duurMetAow.geval g.op with dienst := { (g.duurMetAow.geval g.op).dienst with andersGeeindigd := some w.overleden } } := by rw [Eindegeval.naDoodWerkgever, h, u]; rfl
      rw [n] at k
      simp only [Option.elim_some, Option.map_eq_some_iff] at k
      obtain ⟨x, _, hx⟩ := k
      rw [← hx]; exact Nat.min_le_right ..
  · cases k

/-- **Een contract dat is getekend maar nog niet is ingegaan, kan na de dood van de werkgever ook worden opgezegd.** Het werk zou op 1 mei 2026 beginnen voor bijna vier jaar. Na een opzegging op 15 maart is het op 30 april voorbij, dus voor de eerste werkdag. En eindigt een contract door de dood op 1 maart, dan is 1 maart de laatste dag, ook na een opzegging op die dag. Een vast contract kan gewoon worden opgezegd. -/
theorem art7_675_nogNietIngegaan (p : Sterfopzegger) (hp : p ≠ .partnerVanWerkgever) : let w : Werkgeversoverlijden := { overleden := Datum.nr ⟨2026, 3, 1⟩ }
    let g (ingang op : Datum) : Opzegtermijngeval := { op := op.nr, door := .werknemer, duur := { einde := { dienst := { ingang := ingang.nr, duur := .totEnMet (Datum.nr ⟨2029, 12, 31⟩) } } } }; let e (w : Werkgeversoverlijden) (g : Opzegtermijngeval) := (w.eindeNaOpzegging p g { op := g.op } {}).map Kalender.datumVan
    e w (g ⟨2026, 5, 1⟩ ⟨2026, 3, 15⟩) = some ⟨2026, 4, 30⟩ ∧ e { w with eindigtVolgensOvereenkomst := true } (g ⟨2024, 1, 1⟩ ⟨2026, 3, 1⟩) = some ⟨2026, 3, 1⟩ ∧ e w (g ⟨2024, 1, 1⟩ ⟨2026, 3, 1⟩) = some ⟨2026, 4, 30⟩ ∧
    e w { g ⟨2024, 1, 1⟩ ⟨2026, 3, 15⟩ with duur := { einde := { dienst := { ingang := Datum.nr ⟨2024, 1, 1⟩ } } } } = some ⟨2026, 4, 30⟩ := by
  cases p <;> first | exact absurd rfl hp | decide +kernel

/-- **Liep een contract door omdat niemand het opzegde, dan kan dat na de dood van de werkgever alsnog.** De tijd was om op 31 december 2025, opzegging was nodig en partijen hadden geregeld dat het gewoon doorliep. Na een opzegging op 15 maart is de werknemer op 30 april vrij. Eindigt het contract volgens afspraak door de dood, dan is dat op 1 maart gebeurd en valt er niets op te zeggen. Zonder vereiste opzegging was het al voorbij. -/
theorem art7_675_tijdOm : let w : Werkgeversoverlijden := { overleden := Datum.nr ⟨2026, 3, 1⟩ }
    let e (w : Werkgeversoverlijden) (nodig geregeld : Bool) (op : Datum) := let g : Opzegtermijngeval := { op := op.nr, door := .werknemer, duur := { einde := { dienst := { ingang := Datum.nr ⟨2025, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2025, 12, 31⟩) }, vereiste := { schriftelijkBepaald := nodig } }, gevolgenGeregeld := geregeld } }
      (w.eindeNaOpzegging .werknemer g { op := g.op } {}).map Kalender.datumVan
    e w true true ⟨2026, 3, 15⟩ = some ⟨2026, 4, 30⟩ ∧ e w true false ⟨2026, 3, 15⟩ = some ⟨2026, 4, 30⟩ ∧ e w false true ⟨2026, 3, 15⟩ = none ∧ e { w with eindigtVolgensOvereenkomst := true } true true ⟨2026, 3, 15⟩ = none ∧ e { w with eindigtVolgensOvereenkomst := true } true true ⟨2026, 3, 1⟩ = some ⟨2026, 3, 1⟩ := by decide +kernel

/-- **Voor een vast contract verandert art. 7:675 niets aan de opzegtermijn**, en ook niet voor een tijdelijk contract dat al tussentijds kon worden opgezegd. -/
theorem art7_675_onbepaald (g : Opzegtermijngeval) (h : (g.duurMetAow.geval g.op).dienst.bepaaldeTijd = false) : g.alsOnbepaald = g ∧
    (let t : Opzegtermijngeval := { op := Datum.nr ⟨2026, 3, 15⟩, door := .werkgever, duur := { einde := { dienst := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2027, 12, 31⟩), tussentijds := [.werkgever, .werknemer] } } } }; t.alsOnbepaald.regelmatigEinde = t.regelmatigEinde) := by
  refine ⟨by simp [Opzegtermijngeval.alsOnbepaald, h], by decide +kernel⟩

end Wetgeving.BurgerlijkWetboek
