import Wetgeving.Rijk.Kieswet.HE.Stembureaus
import Wetgeving.Rijk.Kieswet.HJ.Stemming

/-!
# Kieswet, afdeling Vb (hoofdstuk Yb): verkiezingen tijdens een epidemie

Bron: BWBR0004627, toestand 1 oktober 2026 (zie `HA/Begrippen.lean`). In de wet sinds 1 januari 2026 (Stb. 2025, 271); een artikel Yb 3 is er niet.

**De artikelen staan in de wet, maar werken niet vanzelf.** Zij gelden pas voor een verkiezing als er maatregelen zijn volgens art. 58f tot en
met 58i Wet publieke gezondheid én een koninklijk besluit ze van kracht verklaart (art. Yb 1). Of er zo'n besluit is, is hier invoer; wij hebben
er niet naar gezocht. Elke regel hieronder gaat uit van een bepaling die van kracht is, tenzij er iets anders staat.
-/

namespace Wetgeving.Kieswet

/-! ## Art. Yb 1: wanneer deze regels gelden -/

/-- De delen van Nederland waartussen art. Yb 1 lid 2 onderscheid maakt. -/
@[artikel "Yb 1" 2]
inductive Gebiedsdeel where
  | europees | eiland (e : Eiland)
  deriving DecidableEq, Repr

/-- Art. Yb 1 lid 1: een koninklijk besluit kan alleen als er maatregelen zijn en de verkiezing binnen afzienbare tijd is. -/
@[artikel "Yb 1" 1]
def art_Yb1_lid1_besluitMogelijk (maatregelen binnenAfzienbareTijd : Bool) : Bool := maatregelen && binnenAfzienbareTijd

vereist WetPubliekeGezondheid art "58f" voor art_Yb1_lid1_besluitMogelijk omdat "maatregelen: de veilige afstand"
vereist WetPubliekeGezondheid art "58g" voor art_Yb1_lid1_besluitMogelijk omdat "maatregelen: hygiëne en beschermingsmiddelen"
vereist WetPubliekeGezondheid art "58h" voor art_Yb1_lid1_besluitMogelijk omdat "maatregelen: publieke plaatsen; een plaats voor een verkiezing kan niet dicht (lid 3)"
vereist WetPubliekeGezondheid art "58i" voor art_Yb1_lid1_besluitMogelijk omdat "maatregelen: evenementen"

/-- Het koninklijk besluit voor één verkiezing, met de maatregelen waarop het steunt. -/
@[artikel "Yb 1"]
structure Epidemiebesluit where
  /-- De eerste dag waarop het besluit werkt. -/
  vanaf : Dag
  /-- De artikelen van hoofdstuk Yb die het van kracht verklaart. -/
  bepalingen : List String
  /-- De eerste dag zonder maatregelen; `none`: zij lopen nog. -/
  maatregelenVoorbij : Option Dag := none
  /-- Lid 2: de delen van Nederland waar geen maatregelen gelden. -/
  zonderMaatregelen : List Gebiedsdeel := []
  deriving DecidableEq, Repr

vereist WetPubliekeGezondheid art "58e" lid 1 voor Epidemiebesluit omdat "lid 2: onderscheid tussen Europees Nederland en de drie eilanden"

/-- De eerste dag van de vier weken van art. Yb 2. -/
@[artikel "Yb 1" 3, artikel "Yb 2"]
def art_Yb2_begin (v : Verkiezingsdagen) : Dag := v.kandidaatstelling - weken 4

/-- Art. Yb 1: is deze bepaling op `dag` van kracht in dit deel van Nederland? `afgerond` is de dag waarop de verkiezing is afgerond. Houden de
maatregelen op voordat de vier weken van art. Yb 2 beginnen, dan vervallen de regels; daarna blijven zij tot het einde. -/
@[artikel "Yb 1"]
def Epidemiebesluit.vanKracht (b : Epidemiebesluit) (v : Verkiezingsdagen) (afgerond : Dag) (g : Gebiedsdeel) (bepaling : String)
    (dag : Dag) : Bool :=
  b.bepalingen.contains bepaling && !b.zonderMaatregelen.contains g && decide (b.vanaf ≤ dag) && decide (dag < afgerond) &&
    match b.maatregelenVoorbij with
    | none => true
    | some t => decide (dag < t) || decide (art_Yb2_begin v ≤ t)

/-- **Tijdens het spel veranderen de regels niet.** Eindigen de maatregelen als de vier weken al lopen, dan blijft alles gelden tot de verkiezing is
afgerond, alsof zij niet waren geëindigd. Eindigen zij eerder, dan gelden vanaf die dag de gewone regels. -/
theorem art_Yb1_lid3 (b : Epidemiebesluit) (v : Verkiezingsdagen) (afgerond t : Dag) (g : Gebiedsdeel) (a : String) (dag : Dag)
    (ht : b.maatregelenVoorbij = some t) :
    (art_Yb2_begin v ≤ t → b.vanKracht v afgerond g a dag = { b with maatregelenVoorbij := none }.vanKracht v afgerond g a dag) ∧
      (¬ art_Yb2_begin v ≤ t → t ≤ dag → b.vanKracht v afgerond g a dag = false) := by
  constructor
  · intro h; simp [Epidemiebesluit.vanKracht, ht, h]
  · intro h hd
    have : ¬ dag < t := Nat.not_lt.mpr hd
    simp [Epidemiebesluit.vanKracht, ht, h, this]

/-- Zonder maatregelen op Saba gelden daar de gewone regels, ook als het besluit voor de rest van het land werkt. -/
theorem art_Yb1_lid2 (b : Epidemiebesluit) (v : Verkiezingsdagen) (e : Dag) (g : Gebiedsdeel) (a : String) (d : Dag)
    (h : g ∈ b.zonderMaatregelen) : b.vanKracht v e g a d = false := by
  simp [Epidemiebesluit.vanKracht, h]

/-! ## Art. Yb 2: langer de tijd om een lijst te ondersteunen -/

/-- Art. Yb 2: vanaf wanneer een kiezer een ondersteuningsverklaring kan tekenen: vier weken voor de kandidaatstelling, of later als de regel pas
later van kracht wordt. -/
@[artikel "Yb 2"]
def art_Yb2_vanaf (v : Verkiezingsdagen) (vanKrachtSinds : Dag) : Dag := max (art_Yb2_begin v) vanKrachtSinds

/-- **Een laat besluit maakt de termijn korter in plaats van langer.** Komt het op tijd, dan zijn er vier weken in plaats van de twee van art. H 4.
Wordt art. Yb 2 pas in de laatste twee weken van kracht, dan is de termijn naar de letter korter dan zonder besluit, want zij treedt "in
afwijking van" art. H 4 in de plaats. De regering kan dat voorkomen door art. Yb 2 dan niet van kracht te verklaren. -/
theorem art_Yb2_laatBesluit (v : Verkiezingsdagen) (sinds : Dag) :
    (sinds ≤ art_Yb2_begin v → art_Yb2_vanaf v sinds = art_Yb2_begin v) ∧
      (art_H4_lid3_vanaf v < sinds → art_H4_lid3_vanaf v < art_Yb2_vanaf v sinds) := by
  constructor
  · intro h; exact Nat.max_eq_left h
  · intro h; exact Nat.lt_of_lt_of_le h (Nat.le_max_right _ _)

/-- De raadsverkiezing van 2026 als voorbeeld: op tijd begint het tekenen op 5 januari in plaats van 19 januari; met een besluit van 26 januari
is er nog één week. -/
theorem art_Yb2_raad2026 :
    art_Yb2_vanaf raad2026 (Datum.nr ⟨2025, 12, 1⟩) = Datum.nr ⟨2026, 1, 5⟩ ∧ art_H4_lid3_vanaf raad2026 = Datum.nr ⟨2026, 1, 19⟩ ∧
      art_Yb2_vanaf raad2026 (Datum.nr ⟨2026, 1, 26⟩) = Datum.nr ⟨2026, 1, 26⟩ := by decide

/-! ## Art. Yb 4: aanwijzingen op de plaats zelf -/

/-- Een aanwijzing om de maatregelen na te leven. -/
@[artikel "Yb 4"]
inductive Gezondheidsaanwijzing where
  /-- Lid 1, bijvoorbeeld: houd afstand of draag een mondkapje. -/
  | naleven
  /-- Lid 2: de plaats niet betreden of verlaten. -/
  | wegblijvenOfVertrekken
  deriving DecidableEq, Repr

/-- Art. Yb 4: wie haar mag geven. Elk lid van elk bureau, maar iemand weigeren of wegsturen mag alleen de voorzitter; die taak kan hij niet
overdragen, want art. J 13a geldt hier niet. Tot 2026 stond dit in art. Z 11c. -/
@[artikel "Yb 4"]
def art_Yb4_magGeven (maatregelGeldtOpPlaats lidVanBureau voorzitter : Bool) : Gezondheidsaanwijzing → Bool
  | .naleven => maatregelGeldtOpPlaats && (lidVanBureau || voorzitter)
  | .wegblijvenOfVertrekken => maatregelGeldtOpPlaats && voorzitter

vereist WetPubliekeGezondheid art "58f" voor art_Yb4_magGeven omdat "de veilige afstand geldt op de plaats van de verkiezing"
vereist WetPubliekeGezondheid art "58g" voor art_Yb4_magGeven omdat "hygiëne en beschermingsmiddelen op de plaats van de verkiezing"

/-- **Alleen de voorzitter kan een kiezer wegsturen**, net zoals alleen hij de orde handhaaft (art. J 37). -/
theorem art_Yb4_wegsturen (m l v : Bool) (h : art_Yb4_magGeven m l v .wegblijvenOfVertrekken = true) :
    v = true ∧ Stembureautaak.ordeHandhaven.doorVoorzitterVereist true = true := by
  simp only [art_Yb4_magGeven, Bool.and_eq_true] at h
  exact ⟨h.2, rfl⟩

/-! ## Art. Yb 5–Yb 7: een zitting in een digitale omgeving -/

/-- De zittingen waarbij mensen op afstand kunnen meedoen. -/
@[artikel "Yb 5" 1, artikel "Yb 6" 1]
inductive Zitting where
  /-- Art. I 4: over de geldigheid van de lijsten. -/
  | geldigheidLijsten
  /-- Art. O 19: het nationaal briefstembureau. -/
  | nationaalBriefstembureau
  /-- Art. P 20: de uitslag. -/
  | uitslag
  /-- Art. O 4: het hoofdstembureau. -/
  | hoofdstembureau
  deriving DecidableEq, Repr

/-- Een lid van het bureau bij zo'n zitting. -/
@[artikel "Yb 5" 2, artikel "Yb 6" 1, artikel "Yb 7"]
structure Zittingslid where
  opAfstand : Bool := false
  /-- Zichtbaar en hoorbaar herkenbaar, zodat zijn identiteit vaststaat. -/
  herkenbaar : Bool := true
  /-- Art. Yb 7 lid 2: zei openlijk dat de voorzitter namens hem mag tekenen. -/
  laatVoorzitterTekenen : Bool := false
  deriving DecidableEq, Repr

/-- Art. Yb 5 lid 1 en Yb 6 lid 1: is er een digitale omgeving? Bij de drie openbare zittingen altijd, met een live-verbinding voor wie meekijkt. Bij
het hoofdstembureau alleen als een lid op afstand meedoet. -/
@[artikel "Yb 5" 1, artikel "Yb 6" 1]
def art_Yb5_digitaal (z : Zitting) (leden : List Zittingslid) : Bool := z != .hoofdstembureau || leden.any (·.opAfstand)

/-- Art. Yb 5 lid 3 en Yb 6 lid 2: gaat de zitting door? Bij het hoofdstembureau hoeven anderen dan de leden niet te kunnen spreken. -/
@[artikel "Yb 5" 3, artikel "Yb 6" 2]
def art_Yb5_lid3_gaatDoor (z : Zitting) (leden : List Zittingslid) (anderenKunnenSpreken ordeTeHandhaven : Bool) : Bool :=
  leden.all (·.herkenbaar) && ordeTeHandhaven && (z == .hoofdstembureau || anderenKunnenSpreken)

/-- **Valt het beeld van één lid weg, dan kan geen enkele zitting doorgaan.** Komen alle leden van het hoofdstembureau zelf, dan is er geen
digitale omgeving. -/
theorem art_Yb5_eenLidWeg (z : Zitting) (l : List Zittingslid) (m : Zittingslid) (hm : m ∈ l) (h : m.herkenbaar = false) (a o : Bool) :
    art_Yb5_lid3_gaatDoor z l a o = false ∧ (l.all (!·.opAfstand) = true → art_Yb5_digitaal .hoofdstembureau l = false) := by
  constructor
  · have : l.all (·.herkenbaar) = false := by
      rw [List.all_eq_false]; exact ⟨m, hm, by simp [h]⟩
    simp [art_Yb5_lid3_gaatDoor, this]
  · intro ha
    simp only [List.all_eq_true, Bool.not_eq_true'] at ha
    simp only [art_Yb5_digitaal, bne_self_eq_false, Bool.false_or, List.any_eq_false]
    intro x hx; simp [ha x hx]

/-- Hoe het proces-verbaal voor een lid wordt getekend. -/
@[artikel "Yb 7"]
inductive Ondertekening where
  | zelf | doorVoorzitter | niet
  deriving DecidableEq, Repr

/-- Art. Yb 7: wie er is, tekent zelf; voor wie op afstand meedoet, tekent de voorzitter alleen als dat lid het openlijk goedvindt. -/
@[artikel "Yb 7" 1, artikel "Yb 7" 2]
def Zittingslid.ondertekening (l : Zittingslid) : Ondertekening :=
  if !l.opAfstand then .zelf else if l.laatVoorzitterTekenen then .doorVoorzitter else .niet

/-- De voorzitter tekent nooit voor iemand die in de zaal zit, en nooit zonder toestemming. -/
theorem art_Yb7_nietOngevraagd (l : Zittingslid) :
    l.ondertekening = .doorVoorzitter ↔ l.opAfstand = true ∧ l.laatVoorzitterTekenen = true := by
  unfold Zittingslid.ondertekening
  cases l.opAfstand <;> cases l.laatVoorzitterTekenen <;> decide

/-! ## Art. Yb 8, Yb 9 en Yb 12: andere stemlokalen -/

/-- Art. Yb 8 lid 1: burgemeester en wethouders kunnen een stembureau verplaatsen "tot een dag voor de dag van de stemming". Interpretatiekeuze: de dag
ervoor kan het nog; naar de andere lezing is dan de dag dáárvoor de laatste. -/
@[artikel "Yb 8" 1]
def art_Yb8_magVerplaatsen (v : Verkiezingsdagen) (omstandighedenNopen : Bool) (besluit : Dag) : Bool :=
  omstandighedenNopen && decide (besluit + 1 ≤ v.stemming)

/-- Op de stemdag zelf kan het niet meer. Dan rest alleen schorsen door de voorzitter (art. J 38), waarna de burgemeester bepaalt waar het
verdergaat. -/
theorem art_Yb8_nietOpStemdag (v : Verkiezingsdagen) : art_Yb8_magVerplaatsen v true v.stemming = false := by
  exact decide_eq_false (Nat.not_succ_le_self v.stemming)

/-- De soorten stembureaus naar hun tijden. -/
@[artikel "Yb 9" 1, artikel "Yb 9" 2]
inductive Stembureausoort where
  /-- Van half acht tot negen (art. J 1). -/
  | gewoon
  /-- Met eigen tijden (art. J 1a). -/
  | eigenTijden
  /-- Mobiel (art. J 4a). -/
  | mobiel
  deriving DecidableEq, Repr

/-- De twee bijzondere stemlokalen. -/
@[artikel "Yb 9" 1, artikel "Yb 9" 2]
inductive BijzonderLokaal where
  /-- Lid 1: alleen geschikt om te stemmen; het tellen gebeurt ergens anders. -/
  | alleenStemmen
  /-- Lid 2: alleen voor een aangewezen groep, zoals de bewoners van een verpleeghuis. -/
  | beperkteToegang
  deriving DecidableEq, Repr

/-- Art. Yb 9 lid 1 en 2: welk bijzonder lokaal bij welk stembureau kan. -/
@[artikel "Yb 9" 1, artikel "Yb 9" 2]
def art_Yb9_magAanwijzen (s : Stembureausoort) : BijzonderLokaal → Bool
  | .alleenStemmen => s == .gewoon
  | .beperkteToegang => s == .eigenTijden

/-- Elk stembureau kan ten hoogste één van de twee zijn, en een mobiel stembureau geen van beide. -/
theorem art_Yb9_hoogstensEen (s : Stembureausoort) :
    (art_Yb9_magAanwijzen s .alleenStemmen && art_Yb9_magAanwijzen s .beperkteToegang) = false ∧
      (s = .mobiel → ∀ l, art_Yb9_magAanwijzen s l = false) := by
  constructor
  · cases s <;> decide
  · rintro rfl l; cases l <;> decide

/-- Art. Yb 9 lid 1 en Yb 12: wordt er ergens anders geteld, dan niet voor negen uur (art. J 1a lid 3) en met de aantallen vooraf in het
proces-verbaal (lid 4). Een gewoon stembureau sluit om negen uur, dus elk later tijdstip vraagt dat. -/
@[artikel "Yb 9" 1, artikel "Yb 12"]
def art_Yb12_aantallenVooraf (telling : Nat) : Option Bool :=
  if art_J1a_lid3_tellingToegestaan telling then some (art_J1a_lid4_aantallenVooraf art_J1_lid2_tijden.2 telling) else none

/-- **Moeten de biljetten eerst naar een andere plaats, dan ligt het aantal kiezers al vast.** Begint het tellen na negen uur, dan staan de aantallen
vooraf in het proces-verbaal; eerder tellen mag niet. -/
theorem art_Yb12_naVervoer (minuten : Nat) :
    art_Yb12_aantallenVooraf (uur 21 (minuten + 1)) = some true ∧ art_Yb12_aantallenVooraf (uur 20 59) = none := by
  refine ⟨?_, by decide⟩
  have h1 : art_J1a_lid3_tellingToegestaan (uur 21 (minuten + 1)) = true := by
    refine decide_eq_true ?_; show 1260 ≤ 60 * 21 + (minuten + 1); omega
  have h2 : art_J1a_lid4_aantallenVooraf art_J1_lid2_tijden.2 (uur 21 (minuten + 1)) = true := by
    refine decide_eq_true ?_; show 1260 < 60 * 21 + (minuten + 1); omega
  simp [art_Yb12_aantallenVooraf, h1, h2]

/-! ## Art. Yb 9 en Yb 9a: beperkte toegang en waarnemers -/

/-- Art. Yb 9 lid 2 en 3 en Yb 9a lid 3: wie tijdens de stemming in het stemlokaal mag zijn. Bij beperkte toegang geldt art. J 35 lid 1 niet: dan
alleen de aangewezen groep en de waarnemers. -/
@[artikel "Yb 9" 2, artikel "Yb 9" 3, artikel "Yb 9a" 3]
def art_Yb9_magErin (lokaal : Option BijzonderLokaal) (aangewezenGroep waarnemer ordeVerstoord voortgangBelemmerd : Bool) : Bool :=
  if lokaal == some .beperkteToegang then aangewezenGroep || waarnemer else art_J35_magVerblijven true ordeVerstoord voortgangBelemmerd

/-- Art. Yb 9a lid 1: zo'n lokaal vraagt een of meer waarnemers. -/
@[artikel "Yb 9a" 1]
def art_Yb9a_genoegWaarnemers (lokaal : Option BijzonderLokaal) (waarnemers : Nat) : Bool :=
  lokaal != some .beperkteToegang || decide (1 ≤ waarnemers)

/-- **Waar het publiek niet mag komen, kijkt altijd iemand mee.** Een gewone burger mag er niet in; daarom moet er ten minste één waarnemer zijn. In
elk ander lokaal kan iedereen zelf gaan kijken en hoeft dat niet. -/
theorem art_Yb9a_altijdToezicht (l : Option BijzonderLokaal) :
    (art_Yb9_magErin l false false false false = false ↔ art_Yb9a_genoegWaarnemers l 0 = false) ∧
      art_Yb9_magErin l false true false false = true := by
  cases l with
  | none => decide
  | some x => cases x <;> decide

/-- Art. Yb 9a lid 1 en 2: een waarnemer voldoet aan de eisen voor een lid van het stembureau (art. E 4 lid 2), maar is er zelf geen lid of
plaatsvervanger van. -/
@[artikel "Yb 9a" 1, artikel "Yb 9a" 2]
def art_Yb9a_benoembaar (p : Bureaukandidaat) (d : Peildagen) : Bool :=
  art_E4_benoembaar .stembureau p d && !p.andereBureaus.contains .stembureau

/-- Niemand neemt zichzelf waar, en ook geen kandidaat uit deze kieskring of zittend raadslid mag het doen. -/
theorem art_Yb9a_onafhankelijk (p : Bureaukandidaat) (d : Peildagen) (h : art_Yb9a_benoembaar p d = true) :
    Bureau.stembureau ∉ p.andereBureaus ∧ p.kandidaatInDezeKring = false ∧ p.lidVanOrgaan = false := by
  simp only [art_Yb9a_benoembaar, art_E4_benoembaar, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨by simpa using h.2, ?_, h.1.2⟩
  have := h.1.1.2
  simpa using this

/-- Art. Yb 9a lid 5: het verslag van de waarnemer, uiterlijk de dag na de stemming om twaalf uur. -/
@[artikel "Yb 9a" 5]
def art_Yb9a_lid5_verslag : Termijn × Nat := (.naStemming 1, uur 12)

/-- **Het verslag kan te laat zijn voor het gemeentelijk stembureau.** Dat vergadert op dezelfde dag (art. Na 1), en de wet noemt geen beginuur; begint
het 's ochtends, dan hoeft het verslag er nog niet te zijn. -/
theorem art_Yb9a_zelfdeDagAlsTelling (orgaan : Vertegenwoordiging) : art_Yb9a_lid5_verslag.1 ∈ art_Na1_zitting orgaan := by
  cases orgaan <;> decide

/-! ## Art. Yb 10 en Yb 11: documenten -/

/-- Art. Yb 10: bij de aanvraag of het verzoek van een kiezer buiten Nederland (art. D 3, K 7, L 9 en M 7 lid 4) kan een algemene maatregel van bestuur
extra documenten toelaten. -/
@[artikel "Yb 10"]
def art_Yb10_documentVoldoet (vanKracht voldoetAanGewoneRegel toegelatenBijMaatregel : Bool) : Bool :=
  voldoetAanGewoneRegel || (vanKracht && toegelatenBijMaatregel)

/-- Wat een kiezer met zijn identiteitsbewijs doet. -/
@[artikel "Yb 11"]
inductive Documenthandeling where
  | overhandigen | tonen
  deriving DecidableEq, Repr

/-- Art. Yb 11 naast J 25 lid 1, K 11 lid 1 en L 17 lid 2: de kiezer laat zijn document zien in plaats van het af te geven. -/
@[artikel "Yb 11", artikel "J 25" 1, artikel "K 11" 1, artikel "L 17" 2]
def art_Yb11_handeling (vanKracht : Bool) : Documenthandeling := if vanKracht then .tonen else .overhandigen

/-- **Zonder koninklijk besluit verandert er niets**: wie zijn document alleen laat zien, voldoet dan niet aan art. J 25, en extra documenten tellen
niet. Ook met een besluit blijft een document nodig (art. J 24). -/
theorem art_Yb_zonderBesluit (b : Epidemiebesluit) (v : Verkiezingsdagen) (e : Dag) (g : Gebiedsdeel) (d : Dag) (w x : Bool)
    (h : b.bepalingen = []) :
    art_Yb11_handeling (b.vanKracht v e g "Yb 11" d) = .overhandigen ∧ art_Yb10_documentVoldoet (b.vanKracht v e g "Yb 10" d) w x = w ∧
      art_J25_toelating { voorbeeldAanmelding with identificatie := .geen } = .geenGeldigDocument := by
  have hk : ∀ a, b.vanKracht v e g a d = false := by intro a; simp [Epidemiebesluit.vanKracht, h]
  simp [hk, art_Yb11_handeling, art_Yb10_documentVoldoet]
  decide

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- Zonder maatregelen, of zonder verkiezing in zicht, is er geen koninklijk besluit mogelijk. -/
theorem art_Yb1_elkeEis (m v : Bool) : art_Yb1_lid1_besluitMogelijk m v = true ↔ m = true ∧ v = true := by cases m <;> cases v <;> decide

/-- **Een digitale zitting gaat alleen door als het publiek ook iets kan zeggen**, behalve bij het hoofdstembureau. De orde moet altijd te handhaven zijn. -/
theorem art_Yb5_elkeEis (z : Zitting) (a o : Bool) : art_Yb5_lid3_gaatDoor z [{}] a o = true ↔ o = true ∧ (z = .hoofdstembureau ∨ a = true) := by cases z <;> cases a <;> cases o <;> decide

/-- **De waarnemer heeft precies twee etmalen meer dan de kiezer die om een nieuwe stempas komt**: de een kan tot twaalf uur de dag erna, de ander tot twaalf uur de dag ervoor. -/
theorem art_Yb9a_tweeEtmalen : art_Yb9a_lid5_verslag.1.dag raad2026 = art_K3_mondeling.1.dag raad2026 + 2 ∧ art_Yb9a_lid5_verslag.2 = art_K3_mondeling.2 ∧ art_Yb9a_lid5_verslag.2 = 720 := by decide

/-- Waar het publiek beperkt binnen mag, is één waarnemer genoeg en geen te weinig. -/
theorem art_Yb9a_eenGenoeg (n : Nat) : art_Yb9a_genoegWaarnemers (some .beperkteToegang) n = true ↔ 1 ≤ n := by simp [art_Yb9a_genoegWaarnemers]

end Wetgeving.Kieswet
