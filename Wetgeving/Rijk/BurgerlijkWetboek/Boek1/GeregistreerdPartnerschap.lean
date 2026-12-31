import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Naamgebruik
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Nietigverklaring

/-!
# Burgerlijk Wetboek Boek 1, titel 5A: het geregistreerd partnerschap (art. 1:80a–1:80g)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

Veel regels gelden "van overeenkomstige toepassing". `art1_80a_vanToepassing` zegt welke; zo is te zien waar het partnerschap van het huwelijk afwijkt.
Het aangaan, de nietigverklaring en het bewijs rekenen met dezelfde regels als het huwelijk.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Een artikel dat van overeenkomstige toepassing is. `leden` leeg: het hele artikel. -/
@[artikel "1:80a" 4, artikel "1:80d" 2]
structure Toepasselijk where
  artikel : String
  leden : List Nat := []
  deriving DecidableEq, Repr

/-- Valt dit lid onder de verwijzing? -/
def lidGeldt (l : List Toepasselijk) (nummer : String) (lid : Nat := 1) : Bool := l.any fun t => t.artikel == nummer && (t.leden.isEmpty || t.leden.contains lid)

/-- Art. 1:80a lid 4 (stuiting), 5 (het aangaan), 6 (nietigverklaring) en 7 (bewijs): wat ook voor het partnerschap geldt. Van art. 1:53 alleen "tweede tot en met vierde lid"; voor lid 1 heeft
art. 1:80a lid 4 een eigen zin. -/
@[artikel "1:80a" 4, artikel "1:80a" 5, artikel "1:80a" 6, artikel "1:80a" 7]
def art1_80a_vanToepassing : List Toepasselijk :=
  (["1:51", "1:52", "1:54", "1:55", "1:56",
    "1:31", "1:32", "1:37", "1:38", "1:39", "1:41", "1:41a", "1:44", "1:45", "1:45a", "1:46", "1:48", "1:49", "1:58", "1:62", "1:63", "1:64", "1:65", "1:66",
    "1:69", "1:70", "1:71", "1:71a", "1:72", "1:73", "1:74", "1:75", "1:76", "1:77", "1:78", "1:79", "1:80"].map ({ artikel := · })) ++ [{ artikel := "1:53", leden := [2, 3, 4] }]

/-- **Partners hoeven elkaar niets te beloven, en de kerk hoeft niet te wachten**: het jawoord (art. 1:67) en het verbod op een kerkelijke plechtigheid vooraf (art. 1:68) gelden niet
voor een partnerschap. Ook de verklaring van huwelijksbevoegdheid (art. 1:49a) niet. -/
theorem art1_80a_geenJawoord :
    lidGeldt art1_80a_vanToepassing "1:67" = false ∧ lidGeldt art1_80a_vanToepassing "1:68" = false ∧ lidGeldt art1_80a_vanToepassing "1:49a" = false := by decide +kernel

/-- **Het openbaar ministerie kan ook een schijnpartnerschap of een gedwongen partnerschap stuiten, met machtiging van de rechtbank** (art. 1:53 lid 2 tot en met 4); alleen lid 1 is niet
overgenomen. -/
theorem art1_80a_lid4_art53 : [1, 2, 3, 4].map (lidGeldt art1_80a_vanToepassing "1:53" ·) = [false, true, true, true] := by decide +kernel

/-- Art. 1:80a lid 1, 2 en 5: de beletselen voor een partnerschap zijn die voor een huwelijk; ook wie al is getrouwd of geregistreerd kan niet. Het geslacht telt niet. -/
@[artikel "1:80a" 1, artikel "1:80a" 2, artikel "1:80a" 5]
def art1_80a_beletselen (h : Huwelijksvoornemen) : List Huwelijksbeletsel := h.beletselen

/-- Art. 1:80a lid 4: beletselen waarbij het openbaar ministerie moet stuiten en, volgens de laatste zin, de ambtenaar niet mag meewerken: art. 1:31, 1:32, 1:41 en lid 1 en 2. -/
@[artikel "1:80a" 4]
def art1_80a_lid4_weigeren (b : Huwelijksbeletsel) : Bool := b.omMoetStuiten

/-- Art. 1:80a lid 4, laatste zin: mag de ambtenaar meewerken aan de registratie of aan wat eraan voorafgaat? Niet als hem een beletsel bekend is, "of wanneer partijen niet beiden hun toestemming
[...] vrijelijk zullen geven". -/
@[artikel "1:80a" 4]
def art1_80a_lid4_magMeewerken (bekend : List Huwelijksbeletsel) (beidenVrij : Bool) (_waaraan : Medewerking) : Bool := !bekend.any art1_80a_lid4_weigeren && beidenVrij

/-- **Bij een ontbrekende verklaring van neef en nicht mag de ambtenaar geen huwelijk sluiten, maar lid 4 verbiedt hem de registratie niet.** Art. 1:41a geldt wel (lid 5), maar ontbreekt in de lijst
waar art. 1:57 hem voor het huwelijk wel noemt. Bij gebrek aan vrije toestemming is het omgekeerd: daar noemt lid 4 een verbod dat art. 1:57 niet kent. -/
theorem art1_80a_lid4_verschil (w : Medewerking) :
    lidGeldt art1_80a_vanToepassing "1:41a" = true ∧ art1_57_magMeewerken [.verreVerwant] w = false ∧ art1_80a_lid4_magMeewerken [.verreVerwant] true w = true ∧
      art1_57_magMeewerken [] w = true ∧ art1_80a_lid4_magMeewerken [] false w = false ∧ art1_80a_lid4_magMeewerken [.alGehuwd] true w = false := by
  cases w <;> decide +kernel

/-- **Eén bekend beletsel uit lid 4 is genoeg om niet mee te werken**, ook als de ambtenaar daarnaast alleen een ontbrekende verklaring van neef en nicht kent. Kent hij er geen en stemmen beiden vrij
toe, dan verbiedt lid 4 niets. -/
theorem art1_80a_lid4_eenIsGenoeg (bekend : List Huwelijksbeletsel) (b : Huwelijksbeletsel) (h : b ∈ bekend) (s : b.omMoetStuiten = true) (vrij : Bool) (w : Medewerking) :
    art1_80a_lid4_magMeewerken bekend vrij w = false ∧ art1_80a_lid4_magMeewerken [] true w = true := by
  have a : bekend.any art1_80a_lid4_weigeren = true := List.any_eq_true.2 ⟨b, h, s⟩
  simp [art1_80a_lid4_magMeewerken, a]

/-- Art. 1:80a lid 3, 4 en 5: kan het partnerschap worden geregistreerd? Er is geen beletsel, beiden stemmen vrij toe, niets in het dossier staat in de weg (art. 1:44 lid 1 onder b, 1:46, 1:54–1:56, 1:58 en 1:62), de
vorm is in orde (art. 1:63–1:66) en de ambtenaar maakt een akte op. -/
@[artikel "1:80a" 3, artikel "1:80a" 4, artikel "1:80a" 5]
def art1_80a_registreren (h : Huwelijksvoornemen) (d : Huwelijksdossier) (v : Voltrekking) (beidenVrij akteOpgemaakt : Bool) : Bool :=
  (art1_80a_beletselen h).isEmpty && beidenVrij && d.vrij h && v.vormInOrde d.gemeente && akteOpgemaakt

/-- **Is de vorm in orde en stemmen beiden vrij toe, dan kan een partnerschap worden geregistreerd precies wanneer een huwelijk mag worden voltrokken**: een stuiting, de wachttijd en een vermoeden
van schijn houden beide tegen. -/
theorem art1_80a_zoalsHuwelijk (h : Huwelijksvoornemen) (d : Huwelijksdossier) (v : Voltrekking) (vorm : v.vormInOrde d.gemeente = true) :
    art1_80a_registreren h d v true true = magVoltrekken h d ∧ art1_80a_registreren h d v false true = false ∧ art1_80a_registreren h d v true false = false := by
  simp [art1_80a_registreren, art1_80a_beletselen, magVoltrekken, Huwelijksvoornemen.magTrouwen, vorm]

/-- **Twee dagen na de melding kan een partnerschap nog niet worden geregistreerd, en met een openstaande stuiting ook later niet.** Een jawoord is niet nodig, twee getuigen wel. -/
theorem art1_80a_lid5_wachten :
    let h (op : Datum) : Huwelijksvoornemen := { een := { geboren := ⟨1990, 1, 1⟩ }, ander := { geboren := ⟨1991, 1, 1⟩ }, op := op }
    let d : Huwelijksdossier := { gemeente := "Zwolle", gemeld := some (Datum.nr ⟨2024, 2, 9⟩) }
    let v : Voltrekking := { ambtenaarVan := "Zwolle", getuigen := 2, jawoordEen := { neemtAan := false } }
    let s : Huwelijksstuiting := { opposant := .huidigePartner .partnerschap, grond := .beletsel .alGeregistreerd, huwelijksgemeente := "Zwolle", betekendIn := some "Zwolle", woonplaatsGekozenIn := some "Zwolle" }
    art1_80a_registreren (h ⟨2024, 2, 11⟩) d v true true = false ∧ art1_80a_registreren (h ⟨2024, 2, 23⟩) d v true true = true ∧
      art1_80a_registreren (h ⟨2024, 2, 23⟩) { d with stuitingen := [s] } v true true = false ∧
      art1_80a_registreren (h ⟨2024, 2, 23⟩) { d with stuitingen := [{ s with opheffingen := [.verklaringBijNotaris] }] } v true true = true ∧
      art1_80a_registreren (h ⟨2024, 2, 23⟩) d { v with getuigen := 1 } true true = false := by decide +kernel

/-- Art. 1:80a lid 4 en 6: wordt een registratie nietig verklaard? Art. 1:56 en 1:69–1:77 gelden overeenkomstig, dus met dezelfde regel. De gevolgen staan in `Nietigverklaring.gevolg`. -/
@[artikel "1:80a" 4, artikel "1:80a" 6]
def art1_80a_lid6_nietig (f : Nietigheidsfeiten) (verzoek : Option Nietigheidsverzoek) (geding : Option Opheffingsgeding) : Bool := art1_76_nietigVerklaren f verzoek geding

/-- **Alleen het openbaar ministerie kan een schijnpartnerschap laten vernietigen**, en een partner die onder dwang tekende kan het tot hij drie jaar zonder dwang heeft samengewoond. Registreert de
ambtenaar terwijl de rechter nog over een stuiting beslist, dan is ook dat nietig als de stuiting gegrond blijkt. -/
theorem art1_80a_lid6_wie (f : Nietigheidsfeiten) (v : Nietigheidsverzoeker) :
    (art1_80a_lid6_nietig f (some { verzoeker := v, grond := .schijnhuwelijk }) none = true ↔ v = .openbaarMinisterie) ∧
      (art1_80a_lid6_nietig f (some { verzoeker := .getroffenEchtgenoot, grond := .dwang }) none = true ↔ f.samenZonderDwang < 36) ∧
      (let s : Huwelijksstuiting := { opposant := .huidigePartner .partnerschap, grond := .beletsel .alGeregistreerd, huwelijksgemeente := "Zwolle", betekendIn := some "Zwolle", woonplaatsGekozenIn := some "Zwolle" }
       art1_80a_lid6_nietig f none (some { stuiting := s }) = true) := by
  refine ⟨by simp [art1_80a_lid6_nietig, art1_76_nietigVerklaren, art1_69_76_kanVragen], by simp [art1_80a_lid6_nietig, art1_76_nietigVerklaren, art1_69_76_kanVragen], ?_⟩
  intro s
  have h : Opheffingsgeding.nietig { stuiting := s } = true := by decide +kernel
  simp [art1_80a_lid6_nietig, art1_76_nietigVerklaren, h]

/-- Art. 1:80a lid 7: het bewijs van een hier aangegaan partnerschap, met art. 1:78 en 1:79. `akte`: de akte van registratie. -/
@[artikel "1:80a" 7]
def art1_80a_lid7_bewezen (inNederlandAangegaan akte registerOfAkteOntbreekt uiterlijkBezit getuigenOfBescheiden : Bool) : Option Bool :=
  art1_78_79_bewezen inNederlandAangegaan akte registerOfAkteOntbreekt uiterlijkBezit getuigenOfBescheiden

/-- **Wie alleen kan laten zien dat hij als partner werd gezien, bewijst geen partnerschap**: er moet een akte zijn, tenzij het register of de akte ontbreekt. -/
theorem art1_80a_lid7_akte (r u g : Bool) (h : art1_80a_lid7_bewezen true false r u g = some true) : r = true ∧ u = true ∧ g = true := by
  revert h; cases r <;> cases u <;> cases g <;> simp [art1_80a_lid7_bewezen, art1_78_79_bewezen]

/-- Art. 1:80a lid 7 met art. 1:80: wordt betwist dat een kind met uiterlijk bezit van staat uit het partnerschap is geboren, dan bewijst het openlijk samenleven van zijn ouders als partners dat. -/
@[artikel "1:80a" 7]
def art1_80a_lid7_uitPartnerschap (kindBezitVanStaat oudersOpenlijkAlsPartners : Bool) : Bool := art1_80_uitHuwelijk kindBezitVanStaat oudersOpenlijkAlsPartners

/-- **Voor het kind telt het openlijk samenleven, voor de partners zelf niet**: zonder akte is het partnerschap niet bewezen, terwijl wel vaststaat dat het kind eruit is geboren. -/
theorem art1_80a_lid7_kind (b : Bool) :
    art1_80a_lid7_uitPartnerschap b true = b ∧ art1_80a_lid7_uitPartnerschap b false = false ∧ art1_80a_lid7_bewezen true false false true true = some false := by
  cases b <;> decide

/-- Art. 1:80b: titel 6, 7 en 8 (rechten en plichten, gemeenschap, huwelijkse voorwaarden) gelden ook voor partners, zonder de scheiding van tafel en bed. -/
@[artikel "1:80b"]
def art1_80b_titelGeldt (titel : Nat) (overScheidingVanTafelEnBed : Bool) : Bool := decide (6 ≤ titel) && decide (titel ≤ 8) && !overScheidingVanTafelEnBed

/-- **Partners kunnen niet van tafel en bed scheiden**: de titels over rechten en plichten, gemeenschap en voorwaarden gelden, zonder wat daarin over die scheiding staat; titel 9, over de ontbinding van het huwelijk, wordt hier niet
genoemd. -/
theorem art1_80b_tafelEnBed (t : Nat) : art1_80b_titelGeldt t true = false ∧ (art1_80b_titelGeldt t false = true ↔ t = 6 ∨ t = 7 ∨ t = 8) ∧ art1_80b_titelGeldt 9 false = false := by
  simp [art1_80b_titelGeldt]; omega

/-! ## Het einde (art. 1:80c–1:80e) -/

/-- Art. 1:80c lid 1: hoe een partnerschap eindigt. -/
@[artikel "1:80c" 1]
inductive Partnerschapseinde where
  | dood
  /-- b: de vermiste of dood verklaarde leeft nog, en de achterblijver gaat een nieuw partnerschap of huwelijk aan. -/
  | nieuweRelatieNaVermissing
  /-- c: buiten de rechter om, met een ondertekende en gedateerde verklaring van beiden en een advocaat of notaris. -/
  | wederzijdsGoedvinden
  | ontbindingDoorRechter
  | omzettingInHuwelijk
  deriving DecidableEq, Repr

/-- Koppeling met art. 1:9 lid 2: na c en d kan de rechter het gebruik van de naam ontnemen. -/
@[artikel "1:80c" 1]
def Partnerschapseinde.voorNaamgebruik : Partnerschapseinde → Art1_9_Einde
  | .wederzijdsGoedvinden | .ontbindingDoorRechter => .partnerschapArt80c_c_d
  | _ => .anders

/-- **Na een partnerschap kan de naam ook worden ontnomen als er kinderen zijn, na een huwelijk niet.** Art. 1:9 lid 2 stelt de eis dat er geen afstammelingen leven alleen aan de
echtscheiding. Na een nieuwe band (`n`) valt er niets meer te ontnemen. -/
theorem art1_80c_naamMetKinderen (n : Bool) :
    art1_9_lid2_kanOntnemen (.geeindigd Partnerschapseinde.ontbindingDoorRechter.voorNaamgebruik n) true true = !n ∧
      art1_9_lid2_kanOntnemen (.geeindigd (.echtscheiding true) n) true true = false := by cases n <;> exact ⟨rfl, rfl⟩

/-- De feiten rond een vermiste echtgenoot of partner. -/
@[artikel "1:80c" 1, artikel "1:149"]
structure Vermistepartner where
  /-- De dag waarop zijn vermissing (afdeling 2 van titel 18, art. 1:413) of zijn overlijden (afdeling 3, art. 1:426) werd vastgesteld. -/
  vastgesteld : Option Dag
  /-- De dag waarop hij werkelijk stierf. -/
  overleden : Option Dag := none
  /-- De dag waarop de achterblijver een nieuw huwelijk of partnerschap aanging. -/
  nieuweBand : Option Dag
  deriving DecidableEq, Repr

/-- Art. 1:80c lid 1 onder b en 1:149 onder b: eindigt de oude band "door de voltrekking" van de nieuwe, en wanneer? Alleen als de vermissing of het overlijden toen was vastgesteld en de vermiste
"nog in leven is op de dag waarop" de achterblijver de nieuwe band aanging. -/
@[artikel "1:80c" 1, artikel "1:149"]
def Vermistepartner.eindeDoorNieuweBand (v : Vermistepartner) : Option Dag := v.nieuweBand.filter fun d => v.vastgesteld.any (· ≤ d) && v.overleden.all (d ≤ ·)

/-- Art. 1:80c lid 1 onder a en b: hoe en wanneer het partnerschap met een vermiste eindigt: door de nieuwe band, of anders door zijn dood. -/
@[artikel "1:80c" 1]
def art1_80c_eindeNaVermissing (v : Vermistepartner) : Option (Partnerschapseinde × Dag) :=
  match v.eindeDoorNieuweBand with
  | some d => some (.nieuweRelatieNaVermissing, d)
  | none => v.overleden.map (.dood, ·)

/-- **Wie na een vermissing opnieuw trouwt, houdt niet twee partners**: leeft de vermiste nog, dan eindigt het oude partnerschap op de dag van de nieuwe band. Trouwt de achterblijver niet, dan
loopt het partnerschap met een levende vermiste door. Dat gebeurt ook als hij opnieuw trouwt zonder dat de vermissing is vastgesteld. -/
theorem art1_80c_vermist (v w d e : Dag) (h : v ≤ d) (l : d < w) :
    art1_80c_eindeNaVermissing { vastgesteld := some v, nieuweBand := some d } = some (.nieuweRelatieNaVermissing, d) ∧
      art1_80c_eindeNaVermissing { vastgesteld := some v, nieuweBand := none } = none ∧ art1_80c_eindeNaVermissing { vastgesteld := none, nieuweBand := some d } = none ∧
      art1_80c_eindeNaVermissing { vastgesteld := some w, nieuweBand := some d } = none ∧
      (e < d → art1_80c_eindeNaVermissing { vastgesteld := some v, overleden := some e, nieuweBand := some d } = some (.dood, e)) ∧
      (d ≤ e → art1_80c_eindeNaVermissing { vastgesteld := some v, overleden := some e, nieuweBand := some d } = some (.nieuweRelatieNaVermissing, d)) := by
  refine ⟨?_, rfl, rfl, ?_, fun k => ?_, fun k => ?_⟩
  · simp [art1_80c_eindeNaVermissing, Vermistepartner.eindeDoorNieuweBand, Option.filter, h]
  · simp [art1_80c_eindeNaVermissing, Vermistepartner.eindeDoorNieuweBand, Option.filter, Nat.not_le.2 l]
  · simp [art1_80c_eindeNaVermissing, Vermistepartner.eindeDoorNieuweBand, Option.filter, Nat.not_le.2 k]
  · simp [art1_80c_eindeNaVermissing, Vermistepartner.eindeDoorNieuweBand, Option.filter, h, k]

/-- Waarover de overeenkomst gaat. -/
@[artikel "1:80d" 1]
inductive Overeenkomstonderwerp where
  /-- Beiden verklaren dat het partnerschap duurzaam ontwricht is. -/
  | duurzaamOntwricht
  /-- Beiden verklaren dat zij het willen beëindigen. -/
  | willenBeeindigen
  /-- a: levensonderhoud voor de partner die niet genoeg inkomsten heeft en die ook niet in redelijkheid kan verwerven. -/
  | levensonderhoud
  /-- b: wie huurder wordt, of wie de woning en de inboedel tijdelijk mag gebruiken. -/
  | woning
  /-- c: de verdeling van een gemeenschap of de overeengekomen verrekening. -/
  | verdeling
  /-- d: de verevening of verrekening van pensioenrechten. -/
  | pensioen
  deriving DecidableEq, Repr

/-- Art. 1:80d lid 1: moet dit erin staan om geldig te zijn? De overeenkomst betreft "ten minste" de verklaring van beide partners; de onderwerpen a tot en met d "evenwel niet op straffe van
nietigheid". -/
@[artikel "1:80d" 1]
def Overeenkomstonderwerp.opStraffeVanNietigheid : Overeenkomstonderwerp → Bool
  | .duurzaamOntwricht | .willenBeeindigen => true
  | _ => false

/-- Een beëindiging met wederzijds goedvinden. -/
@[artikel "1:80c" 1, artikel "1:80c" 2, artikel "1:80c" 3, artikel "1:80d" 1, artikel "1:80d" 3]
structure BeeindigingGoedvinden where
  getekendDoorBeiden : Bool := true
  /-- Ondertekend door "een of meer advocaten of notarissen". -/
  getekendDoorAdvocaatOfNotaris : Bool := true
  gedateerd : Bool := true
  /-- Uit de verklaring blijkt "dat en op welk tijdstip" zij de overeenkomst sloten. -/
  noemtTijdstipOvereenkomst : Bool := true
  onderwerpen : List Overeenkomstonderwerp := [.duurzaamOntwricht, .willenBeeindigen, .levensonderhoud, .woning, .verdeling, .pensioen]
  /-- Art. 1:80c lid 3 onder a: al dan niet samen gezag over een gezamenlijk kind. -/
  gezagOverGezamenlijkKind : Bool := false
  /-- Lid 3 onder b: samen gezag op grond van art. 1:253sa of 1:253t. -/
  gezagSamenMetPartner : Bool := false
  overeenkomst : Dag
  ontvangenDoorAmbtenaar : Dag
  /-- Lid 2: hier aangegaan, of anders voldaan aan art. 4 lid 4 van het Wetboek van Burgerlijke Rechtsvordering. -/
  inNederlandAangegaan : Bool := true
  rechtsmachtAlsRechter : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:80d lid 1: is de overeenkomst geldig wat haar onderwerpen betreft? -/
@[artikel "1:80d" 1]
def BeeindigingGoedvinden.overeenkomstGeldig (b : BeeindigingGoedvinden) : Bool :=
  (([.duurzaamOntwricht, .willenBeeindigen, .levensonderhoud, .woning, .verdeling, .pensioen] : List Overeenkomstonderwerp).filter (·.opStraffeVanNietigheid)).all b.onderwerpen.contains

/-- Art. 1:80d lid 3: heeft de verklaring de ambtenaar "uiterlijk drie maanden na het sluiten van de overeenkomst" bereikt? De Algemene termijnenwet verlengt een termijn die in een weekend of op
een feestdag eindigt. -/
@[artikel "1:80d" 3]
def BeeindigingGoedvinden.opTijd (b : BeeindigingGoedvinden) : Bool :=
  decide (b.overeenkomst ≤ b.ontvangenDoorAmbtenaar) && (AlgemeneTermijnenwet.einddag b.overeenkomst (.maanden 3)).any (b.ontvangenDoorAmbtenaar ≤ ·)

/-- Art. 1:80c lid 1 onder c, 2 en 3 en 1:80d lid 1 en 3: mag de ambtenaar de verklaring inschrijven? -/
@[artikel "1:80c" 1, artikel "1:80c" 2, artikel "1:80c" 3, artikel "1:80d" 1, artikel "1:80d" 3]
def BeeindigingGoedvinden.inschrijven (b : BeeindigingGoedvinden) : Bool :=
  b.getekendDoorBeiden && b.getekendDoorAdvocaatOfNotaris && b.gedateerd && b.noemtTijdstipOvereenkomst && b.overeenkomstGeldig && !b.gezagOverGezamenlijkKind && !b.gezagSamenMetPartner &&
    b.opTijd && (b.inNederlandAangegaan || b.rechtsmachtAlsRechter)

/-- **Afspraken over alimentatie, huis, verdeling en pensioen mogen ontbreken; de verklaring dat het partnerschap duurzaam ontwricht is niet.** Ook een verklaring zonder datum, of die niet zegt
wanneer de overeenkomst is gesloten, wordt niet ingeschreven. -/
theorem art1_80cd_verklaring (b : BeeindigingGoedvinden) (h : b.inschrijven = true) :
    { b with onderwerpen := [.duurzaamOntwricht, .willenBeeindigen] }.inschrijven = true ∧ { b with onderwerpen := [.willenBeeindigen, .levensonderhoud, .woning, .verdeling, .pensioen] }.inschrijven = false ∧
      { b with onderwerpen := [.duurzaamOntwricht] }.inschrijven = false ∧ { b with gedateerd := false }.inschrijven = false ∧ { b with noemtTijdstipOvereenkomst := false }.inschrijven = false := by
  have e (l : List Overeenkomstonderwerp) : { b with onderwerpen := l }.opTijd = b.opTijd := rfl
  simp [BeeindigingGoedvinden.inschrijven, BeeindigingGoedvinden.overeenkomstGeldig, Overeenkomstonderwerp.opStraffeVanNietigheid, e] at h ⊢
  simp [h]

/-- **Eindigen de drie maanden op een zondag, dan is maandag nog op tijd.** Overeenkomst van 1 november 2025: 1 februari 2026 is een zondag. Een verklaring die de ambtenaar op de dag van de overeenkomst
bereikt, is ook op tijd; een van daarvoor niet. -/
theorem art1_80d_lid3_zondag :
    let b (d : Datum) : BeeindigingGoedvinden := { overeenkomst := Datum.nr ⟨2025, 11, 1⟩, ontvangenDoorAmbtenaar := d.nr }
    (b ⟨2026, 2, 2⟩).inschrijven = true ∧ (b ⟨2026, 2, 3⟩).inschrijven = false ∧ (b ⟨2025, 10, 31⟩).inschrijven = false ∧ (b ⟨2025, 11, 1⟩).inschrijven = true := by decide +kernel

/-- **Partners met gezag over een gezamenlijk kind moeten naar de rechter.** -/
theorem art1_80c_lid3_metKind (b : BeeindigingGoedvinden) (h : b.gezagOverGezamenlijkKind = true) : b.inschrijven = false := by
  simp [BeeindigingGoedvinden.inschrijven, h]

vereist WetboekVanBurgerlijkeRechtsvordering art "4" lid 4 voor BeeindigingGoedvinden.inschrijven omdat "art. 1:80c lid 2: rechtsmacht bij een buitenlands partnerschap"

/-- Art. 1:80d lid 2 en 1:80e lid 1: welke regels over echtscheiding gelden. `rechter`: ontbinding door de rechter; anders met wederzijds goedvinden. Dan gelden van art. 1:157 alleen "eerste tot
en met zesde lid" en van art. 1:159 alleen "eerste en derde lid". -/
@[artikel "1:80d" 2, artikel "1:80e" 1]
def art1_80de_vanToepassing (rechter : Bool) : List Toepasselijk :=
  if rechter then ["1:151", "1:153", "1:154", "1:155", "1:156", "1:157", "1:158", "1:159", "1:159a", "1:160", "1:164", "1:165"].map ({ artikel := · })
  else [{ artikel := "1:155" }, { artikel := "1:157", leden := [1, 2, 3, 4, 5, 6] }, { artikel := "1:158" }, { artikel := "1:159", leden := [1, 3] }, { artikel := "1:159a" }, { artikel := "1:160" },
    { artikel := "1:164" }]

/-- **Voor wie zonder rechter uit elkaar gaat, wijst art. 1:80d niet naar de alimentatie door de rechter (art. 1:156) en het voortgezet gebruik van de woning (art. 1:165).** Letterlijk gelezen
gelden die alleen bij ontbinding door de rechter, en moeten partners het zelf regelen (art. 1:158). -/
theorem art1_80d_geenArt156 :
    lidGeldt (art1_80de_vanToepassing false) "1:156" = false ∧ lidGeldt (art1_80de_vanToepassing false) "1:165" = false ∧
      (art1_80de_vanToepassing false).all (fun t => lidGeldt (art1_80de_vanToepassing true) t.artikel) = true := by decide +kernel

/-- **Wie zonder rechter uit elkaar gaat, kan de rechter niet op grond van art. 1:157 lid 7 om verlenging van de alimentatie vragen**; na een ontbinding door de rechter wel. Ook art. 1:159 lid 2
geldt dan niet. -/
theorem art1_80d_lid2_leden :
    [1, 2, 3, 4, 5, 6, 7].map (lidGeldt (art1_80de_vanToepassing false) "1:157" ·) = [true, true, true, true, true, true, false] ∧ [1, 2, 3].map (lidGeldt (art1_80de_vanToepassing false) "1:159" ·) = [true, false, true] ∧
      lidGeldt (art1_80de_vanToepassing true) "1:157" 7 = true ∧ lidGeldt (art1_80de_vanToepassing true) "1:159" 2 = true := by decide +kernel

/-- Art. 1:80f: wie na het einde "opnieuw" met elkaar een partnerschap aangaat of trouwt, wordt behandeld alsof er geen einde was; handelingen uit de tussentijd worden beoordeeld naar hun eigen
moment (zo ook art. 1:99 lid 3, 1:166 en 1:176 lid 2). `metElkaar`: de nieuwe band is met dezelfde partner. `true`: de regels van tijdens de relatie. -/
@[artikel "1:80f", artikel "1:166", artikel "1:176" 2]
def regelsTijdensRelatie (metElkaar : Bool) (einde nieuw : Dag) (rechtshandelingOp : Option Dag) : Bool :=
  match rechtshandelingOp with
  | some d => decide (d < einde) || (metElkaar && decide (nieuw ≤ d))
  | none => metElkaar

/-- **Trouwt iemand na het einde met een ander, dan herleeft het oude partnerschap niet.** Gaat hij met dezelfde partner verder, dan wel, maar een handeling uit de tussentijd blijft wat zij was. -/
theorem art1_80f_metElkaar (e n d : Dag) (h : e ≤ d) (k : d < n) (l : e ≤ n) :
    regelsTijdensRelatie true e n none = true ∧ regelsTijdensRelatie true e n (some n) = true ∧ regelsTijdensRelatie true e n (some d) = false ∧
      regelsTijdensRelatie false e n none = false ∧ regelsTijdensRelatie false e n (some n) = false := by
  simp [regelsTijdensRelatie, Nat.not_lt.2 h, Nat.not_le.2 k, Nat.not_lt.2 l]

/-! ## Omzetting (art. 1:80g) -/

/-- Art. 1:80g lid 1: waarin een band kan worden omgezet. Een huwelijk in niets: afdeling 5A van titel 5, "Omzetting van een huwelijk in een geregistreerd partnerschap", staat nog in de wet, maar
haar enige artikel (1:77a) is vervallen. -/
@[artikel "1:80g" 1]
def Bandsoort.omzettenIn : Bandsoort → Option Bandsoort
  | .partnerschap => some .huwelijk
  | .huwelijk => none

/-- Art. 1:80g lid 1 en 2: kan de ambtenaar van deze gemeente een akte van omzetting opmaken? Twee partners maken kenbaar dat zij dat willen en verschijnen in persoon of met een bijzondere
gevolmachtigde (art. 1:65 en 1:66). Wonen zij buiten Nederland en is een van hen Nederlander, dan gebeurt het in Den Haag. Gekozen lezing: de eerste zin stelt geen eis van nationaliteit, dus twee
partners die geen Nederlander zijn en buiten Nederland wonen kunnen bij elke gemeente terecht. Andere lezing: de tweede zin regelt het omzetten vanuit het buitenland helemaal, en dan kunnen zij
hier niet omzetten. -/
@[artikel "1:80g" 1, artikel "1:80g" 2]
def art1_80g_omzetten (huidig : Bandsoort) (beidenGemeld eenNederlander wonenBuitenNederland : Bool) (een ander : Huwelijksverschijning) (gemeente : String) : Bool :=
  huidig.omzettenIn == some .huwelijk && beidenGemeld && een.inOrde && ander.inOrde && (!alleenInDenHaag eenNederlander wonenBuitenNederland || gemeente == "'s-Gravenhage")

/-- **Twee Belgen in Antwerpen kunnen hun Nederlandse partnerschap in elke gemeente laten omzetten; woont er een Nederlander bij, dan alleen in Den Haag.** Voor een melding van een huwelijk (art.
1:44 lid 1) moet er wel een Nederlander of een gewone verblijfplaats hier zijn. -/
theorem art1_80g_tweeBelgen (g : String) :
    art1_80g_omzetten .partnerschap true false true .inPersoon .inPersoon g = true ∧ art1_80g_omzetten .partnerschap true true true .inPersoon .inPersoon g = (g == "'s-Gravenhage") ∧
      art1_80g_omzetten .partnerschap true true false .inPersoon .inPersoon g = true ∧ art1_44_melden false false true g = false := by
  simp [art1_80g_omzetten, Bandsoort.omzettenIn, Huwelijksverschijning.inOrde, alleenInDenHaag, art1_44_melden]

/-- **Een algemene of onderhandse volmacht is ook voor een omzetting niet genoeg.** -/
theorem art1_80g_lid2_volmacht (n b x y z : Bool) (g : String) (h : art1_80g_omzetten .partnerschap true n b .inPersoon (.gevolmachtigde x y z) g = true) : x = true ∧ y = true ∧ z = true := by
  simp only [art1_80g_omzetten, Huwelijksverschijning.inOrde, Bool.and_eq_true] at h
  exact ⟨h.1.2.1.1, h.1.2.1.2, h.1.2.2⟩

/-- **Omzetten kan maar één kant op**: een huwelijk wordt nooit een partnerschap, ook niet als het eerst een partnerschap was. -/
theorem art1_80g_eenRichting (b : Bandsoort) (m n w : Bool) (x y : Huwelijksverschijning) (g : String) :
    b.omzettenIn ≠ some .partnerschap ∧ b.omzettenIn.bind (·.omzettenIn) = none ∧ art1_80g_omzetten .huwelijk m n w x y g = false := by
  cases b <;> simp [Bandsoort.omzettenIn, art1_80g_omzetten]

/-- Art. 1:80g lid 3: op het moment van de akte eindigt het partnerschap en begint het huwelijk; er zit dus geen dag tussen. -/
@[artikel "1:80g" 3]
def art1_80g_statusOp (geregistreerd omgezet op : Dag) : Option Partnerschapseinde × Bool × Bool :=
  let partnerschap := decide (geregistreerd ≤ op) && decide (op < omgezet)
  let huwelijk := decide (omgezet ≤ op)
  (if huwelijk then some .omzettingInHuwelijk else none, partnerschap, huwelijk)

theorem art1_80g_naadloos (g o op : Dag) (h : g ≤ op) :
    ((art1_80g_statusOp g o op).2.1 != (art1_80g_statusOp g o op).2.2) = true := by
  simp only [art1_80g_statusOp]
  by_cases h2 : o ≤ op
  · simp [h2, Nat.not_lt.2 h2]
  · simp [h2, h, Nat.not_le.1 h2]

/-- **Vanaf de akte van omzetting is het partnerschap voorbij**, en daarmee eindigt het zoals art. 1:80c lid 1 onder e zegt. -/
theorem art1_80g_voorbij (g o op : Dag) (h : o ≤ op) : art1_80g_statusOp g o op = (some .omzettingInHuwelijk, false, true) := by
  simp [art1_80g_statusOp, h, Nat.not_lt.2 h]

/-- Art. 1:80g lid 3, tweede zin: wie de ouders van een kind zijn nadat zijn (stief)ouders hun partnerschap omzetten. Voor een kind "voor de omzetting" geboren verandert er niets, of er nu een
familierechtelijke betrekking was of niet; voor een later kind geldt de afstamming bij een huwelijk (`volgensAfstamming`). -/
@[artikel "1:80g" 3]
def art1_80g_lid3_ouders (geboren omgezet : Dag) (oudersVooraf volgensAfstamming : List Nat) : List Nat := if geboren < omgezet then oudersVooraf else volgensAfstamming

/-- **Wie niet de juridische ouder van het kind van zijn partner was, wordt dat niet door de omzetting in een huwelijk**, en wie het al was, blijft het. -/
theorem art1_80g_lid3_kinderen (geboren omgezet : Dag) (vooraf later : List Nat) (p : Nat) (h : geboren < omgezet) :
    p ∈ art1_80g_lid3_ouders geboren omgezet vooraf later ↔ p ∈ vooraf := by simp [art1_80g_lid3_ouders, h]

end Wetgeving.BurgerlijkWetboek
