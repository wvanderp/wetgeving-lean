import Basis.Verwijzing
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.Gemeentewet.H09.Raad
import Wetgeving.Rijk.Gemeentewet.H10.College
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Bijlage1.BebouwdeKommen
import Basis.Looptijd

/-!
# Marktverordening en Inrichtingsplan Weekmarkt Nissewaard 2015

* Marktverordening Nissewaard 2015 (CVDR353987/1), raadsbesluit van 2 januari 2015.
* Inrichtingsplan Weekmarkt Nissewaard 2015 (CVDR396232/2, Gemeenteblad 2023, 436410),
  collegebesluit; de markten hieronder gelden zo sinds 11 oktober 2023.

Dit zijn de markten waarnaar APV 5:14 lid 2 b, 5:17 lid 2 a en 5:22 lid 2 a verwijzen (markten
die het college op grond van art. 160 lid 1 Gemeentewet instelt).
-/

namespace Wetgeving.MarktverordeningNissewaard

open Wetgeving.APVNissewaard2020.Bijlage1 (Kern)

/-- Marktverordening art. 20: in werking op 11 februari 2015, met terugwerkende kracht tot en
met 1 januari 2015. -/
@[artikel "20"]
def art20_looptijd : Looptijd := ⟨⟨2015, 1, 1⟩, none⟩

/-- Marktverordening art. 20: de dag van inwerkingtreding, de dag na de bekendmaking. -/
@[artikel "20"]
def art20_inwerkingtreding : Datum := ⟨2015, 2, 11⟩

/-- Inrichtingsplan, versie 2: geldt sinds 11 oktober 2023. -/
def plan_looptijd : Looptijd := ⟨⟨2023, 10, 11⟩, none⟩

/-! ## Inrichtingsplan art. 1: dag, tijd en plaats -/

/-- De drie marktterreinen (bijlagen 1a–1c). -/
inductive Marktterrein where
  /-- Nabij de Dorpskerk, Eerste Heulbrugstraat, Spijkenisse. -/
  | eersteHeulbrugstraat
  /-- Breedstraat, Zuidland. -/
  | breedstraat
  /-- Nico de Regtplein, Heenvliet. -/
  | nicoDeRegtplein
  deriving DecidableEq, Repr

/-- De kern waarin het terrein ligt. Voor het Nico de Regtplein noemt het plan geen kern; die
volgt uit bijlage 1 bij de Nadere regels standplaatsen Nissewaard 2023. -/
def Marktterrein.kern : Marktterrein → Kern
  | .eersteHeulbrugstraat => .spijkenisse
  | .breedstraat => .zuidland
  | .nicoDeRegtplein => .heenvliet

/-- Een markt: het terrein en de markttijd in minuten na middernacht. -/
structure Markt where
  terrein : Marktterrein
  van : Nat
  tot : Nat
  deriving DecidableEq, Repr

/-- Inrichtingsplan art. 1 lid 1: de markt van elke weekdag. -/
def plan_art1_lid1_markt : Weekdag → Option Markt
  | .dinsdag | .zaterdag => some ⟨.eersteHeulbrugstraat, klok 9 0, klok 16 0⟩
  | .woensdag => some ⟨.breedstraat, klok 9 0, klok 15 0⟩
  | .vrijdag => some ⟨.nicoDeRegtplein, klok 9 0, klok 15 0⟩
  | _ => none

/-- Inrichtingsplan art. 1 lid 3: Nieuwjaarsdag, eerste en tweede Kerstdag en de dag waarop de
verjaardag van de Koning wordt gevierd. -/
def plan_art1_lid3_uitgezonderdeDag (d : Datum) : Bool :=
  d == ⟨d.jaar, 1, 1⟩ || d == ⟨d.jaar, 12, 25⟩ || d == ⟨d.jaar, 12, 26⟩ ||
    d == AlgemeneTermijnenwet.koningsdag d.jaar

/-- Wat het college voor een dag heeft vastgesteld. -/
structure Dagbesluit where
  /-- Lid 3 slot: volgens een enquête komen voldoende vergunninghouders. -/
  enqueteVoldoende : Bool := false
  /-- Lid 4: geen markt wegens een grootschalig evenement, naar het oordeel van het college. -/
  geenMarktWegensEvenement : Bool := false
  /-- Lid 2: tijdelijke afwijking om dringende redenen. `some none`: de markt is opgeheven;
  `some (some m)`: in plaats daarvan markt `m`. -/
  afwijkingLid2 : Option (Option Markt) := none

/-- Inrichtingsplan art. 1: de weekmarkt die op datum `d` wordt gehouden. -/
def plan_art1_marktOp (d : Datum) (b : Dagbesluit := {}) : Option Markt :=
  if !plan_looptijd.geldtOp d then none else
  match b.afwijkingLid2 with
  | some m => m
  | none =>
    if b.geenMarktWegensEvenement || (plan_art1_lid3_uitgezonderdeDag d && !b.enqueteVoldoende)
    then none else plan_art1_lid1_markt (Kalender.weekdag d.nr)

/-- Is er op dit terrein, deze datum en deze minuut een door het college ingestelde weekmarkt?
Koppelpunt voor `Verkoopactiviteit.opGemeentewetMarkt` (APV 5:14, 5:17 en 5:22). -/
def opWeekmarkt (t : Marktterrein) (d : Datum) (minuut : Nat) (b : Dagbesluit := {}) : Bool :=
  (plan_art1_marktOp d b).any fun m => m.terrein == t && inTijdvak m.van m.tot minuut

/-- 9 februari 2024 is een vrijdag: tot 15.00 uur markt op het Nico de Regtplein, elders niet. -/
example : opWeekmarkt .nicoDeRegtplein ⟨2024, 2, 9⟩ (klok 12 0) = true ∧
    opWeekmarkt .nicoDeRegtplein ⟨2024, 2, 9⟩ (klok 15 0) = false ∧
    opWeekmarkt .breedstraat ⟨2024, 2, 9⟩ (klok 12 0) = false := by decide

/-- Koningsdag 2024 viel op een zaterdag: geen markt, tenzij de enquête genoeg animo toont. -/
example : plan_art1_marktOp ⟨2024, 4, 27⟩ = none ∧
    (plan_art1_marktOp ⟨2024, 4, 27⟩ { enqueteVoldoende := true }).isSome = true := by decide

/-- Zonder afwijkend besluit is er op maandag, donderdag en zondag nergens weekmarkt. -/
theorem plan_art1_geenMarktdag (d : Datum) (b : Dagbesluit) (h : b.afwijkingLid2 = none)
    (hd : plan_art1_lid1_markt (Kalender.weekdag d.nr) = none) :
    plan_art1_marktOp d b = none := by
  simp [plan_art1_marktOp, h, hd]

/-- Jaarmarkten: een afzonderlijk instellingsbesluit is niet gevonden. -/
def jaarmarktbesluit : Vindstatus := .nietGevonden

/-! ## Inrichtingsplan art. 2: standplaatsen -/

/-- Art. 2 lid 1: het vastgestelde aantal standplaatsen. -/
@[artikel "2" 1]
def plan_art2_lid1_aantal : Weekdag → Nat
  | .dinsdag => 45
  | .zaterdag => 53
  | .woensdag => 6
  | .vrijdag => 10
  | _ => 0

/-- Art. 2 lid 3: de vaste standplaatsnummers van de dinsdagmarkt, "1 tot en met 45 + 42A". -/
@[artikel "2" 3]
def plan_art2_dinsdagNummers : List String :=
  (List.range 45).map (fun n => toString (n + 1)) ++ ["42A"]

/-- **Bevinding**: op dinsdag zijn 46 vaste standplaatsen aangewezen bij een vastgesteld aantal
van 45. -/
theorem plan_art2_dinsdag_eenTeVeel :
    plan_art2_dinsdagNummers.length = plan_art2_lid1_aantal .dinsdag + 1 := by decide

/-- Art. 2 lid 4: alleen hier mag met verwarmingstoestellen of gasflessen worden bereid. -/
@[artikel "2" 4]
def plan_art2_lid4_bakplaatsen : Weekdag → List Nat
  | .dinsdag => [1, 2, 3, 4, 8, 9, 10, 11, 23, 33, 34, 35, 36, 41, 43, 44, 45]
  | .zaterdag => [1, 2, 3, 4, 8, 9, 10, 11, 27, 41, 42, 43, 44, 49, 51, 52, 53]
  | _ => []

/-! ## Marktverordening: vergunningen -/

/-- De vier vergunningen van art. 3. -/
inductive Vergunning where
  | vasteStandplaats
  | dagplaats
  | standwerk
  | bedien
  deriving DecidableEq, Repr

/-- Wat iemand op de markt doet. -/
inductive Marktactiviteit where
  /-- Lid 1: een standplaats voor markthandel innemen. -/
  | standplaatsInnemen
  /-- Lid 4: als standwerker optreden. -/
  | standwerken
  /-- Lid 5: vergunninghouders tegen betaling van eten of drinken voorzien. -/
  | bedienen
  deriving DecidableEq, Repr

/-- Art. 3 leden 1, 4 en 5: welke vergunning volstaat voor welke activiteit. -/
@[artikel "3"]
def art3_volstaat : Marktactiviteit → Vergunning → Bool
  | .standplaatsInnemen, .vasteStandplaats | .standplaatsInnemen, .dagplaats => true
  | .standwerken, .standwerk => true
  | .bedienen, .bedien => true
  | _, _ => false

/-- Art. 3: verboden zonder een passende vergunning van burgemeester en wethouders. -/
@[artikel "3"]
def art3_verboden (a : Marktactiviteit) (v : List Vergunning) : Bool := !v.any (art3_volstaat a)

/-- Art. 3 lid 7: alleen een handelingsbekwame natuurlijke persoon die hier mag werken. -/
@[artikel "3" 7]
def art3_lid7_verleenbaar (natuurlijkPersoon handelingsbekwaam arbeidsgerechtigd : Bool) : Bool :=
  natuurlijkPersoon && handelingsbekwaam && arbeidsgerechtigd

/-- Art. 3 leden 1, 4 en 5: elke vergunning dekt maar één soort activiteit. Wie op de markt twee dingen doet, heeft er twee nodig. -/
theorem art3_tweeActiviteiten_tweeVergunningen (a b : Marktactiviteit) (v : Vergunning) (h : a ≠ b) :
    art3_verboden a [v] = true ∨ art3_verboden b [v] = true := by
  cases a <;> cases b <;> cases v <;> first | exact absurd rfl h | decide

/-- Een standplaatsvergunning geeft geen recht om te standwerken. -/
example : art3_verboden .standwerken [.vasteStandplaats, .dagplaats, .bedien] = true := by decide

/-- Art. 7 lid 4: om 08.30 uur niet ingenomen en geen tegenbericht: de vergunning vervalt voor
de rest van de dag. `ingenomenOm`: minuut waarop de plaats is ingenomen. -/
@[artikel "7" 4]
def art7_lid4_vervaltVoorDeDag (ingenomenOm : Option Nat) (tegenbericht : Bool) : Bool :=
  !tegenbericht && !ingenomenOm.any (fun m => decide (m ≤ klok 8 30))

/-- Een uitsluitingsgrond van art. 9 lid 2, met het aantal marktdagen geleden. -/
structure Uitsluitingsgrond where
  marktdagenGeleden : Nat
  /-- Art. 9 lid 3: het college bepaalt dat de grond niet geldt. -/
  buitenToepassing : Bool := false
  deriving DecidableEq, Repr

/-- Art. 9 lid 2: komt een gegadigde in aanmerking voor een dagplaats? Het college kan voor een gegadigde
"een langere termijn" dan vier marktdagen nemen (lid 3), geen kortere; wel kan het een grond buiten toepassing laten. -/
@[artikel "9" 2, artikel "9" 3]
def art9_lid2_komtInAanmerking (aanvraagOm : Nat) (voldoetAanBranche : Bool)
    (gronden : List Uitsluitingsgrond) (langereTermijn : Nat := 4) : Bool :=
  decide (aanvraagOm < klok 8 30) && voldoetAanBranche &&
    !gronden.any (fun g => decide (1 ≤ g.marktdagenGeleden ∧ g.marktdagenGeleden ≤ max 4 langereTermijn) &&
      !g.buitenToepassing)

/-- Art. 7 lid 4 en art. 9 lid 2 sluiten op elkaar aan bij 08.30 uur. De vergunninghouder is precies om 08.30 uur nog op tijd; de
gegadigde voor een dagplaats is dan te laat, want hij moet vóór 08.30 uur aanvragen. -/
theorem art7_art9_halfNegen :
    art7_lid4_vervaltVoorDeDag (some (klok 8 30)) false = false ∧
      art7_lid4_vervaltVoorDeDag (some (klok 8 31)) false = true ∧
      art7_lid4_vervaltVoorDeDag none false = true ∧ art7_lid4_vervaltVoorDeDag none true = false ∧
      art9_lid2_komtInAanmerking (klok 8 29) true [] = true ∧
      art9_lid2_komtInAanmerking (klok 8 30) true [] = false := by decide

/-- Wie op tijd een dagplaats aanvraagt, weet dus nog niet of er door te laat komen een vaste plaats vrijkomt: een vergunninghouder
die op dat moment zijn plaats inneemt, is altijd op tijd. -/
theorem art9_aanvraagVoorVrijkomen (om : Nat) (branche : Bool) (gronden : List Uitsluitingsgrond) (termijn : Nat)
    (h : art9_lid2_komtInAanmerking om branche gronden termijn = true) :
    art7_lid4_vervaltVoorDeDag (some om) false = false := by
  simp only [art9_lid2_komtInAanmerking, Bool.and_eq_true, decide_eq_true_eq] at h
  have := h.1.1
  simp [art7_lid4_vervaltVoorDeDag]
  omega

/-- Art. 9 leden 2 en 3: wangedrag van vier marktdagen geleden sluit nog uit, van vijf niet meer. Een kortere termijn helpt de
gegadigde niet, een langere kan hem wel uitsluiten; alleen een grond buiten toepassing laten opent de weg. -/
theorem art9_vierMarktdagen (korter : Nat) (h : korter ≤ 4) :
    art9_lid2_komtInAanmerking (klok 8 0) true [⟨4, false⟩] korter = false ∧
      art9_lid2_komtInAanmerking (klok 8 0) true [⟨5, false⟩] = true ∧
      art9_lid2_komtInAanmerking (klok 8 0) true [⟨5, false⟩] 5 = false ∧
      art9_lid2_komtInAanmerking (klok 8 0) true [⟨4, true⟩] = true := by
  refine ⟨?_, by decide, by decide, by decide⟩
  simp [art9_lid2_komtInAanmerking, Nat.max_eq_left h]

/-- Art. 14 lid 1: niet meer dan 3 uur vóór en 1,5 uur na de markt ruimte innemen. -/
@[artikel "14" 1]
def art14_lid1_verboden (m : Markt) (minuut : Nat) : Bool :=
  decide (minuut + 180 < m.van) || decide (m.tot + 90 < minuut)

/-- Op de dinsdagmarkt mag dat dus van 06.00 tot en met 17.30 uur. -/
theorem art14_dinsdag (minuut : Nat) :
    art14_lid1_verboden ⟨.eersteHeulbrugstraat, klok 9 0, klok 16 0⟩ minuut = false ↔
      klok 6 0 ≤ minuut ∧ minuut ≤ klok 17 30 := by
  have h : art14_lid1_verboden ⟨.eersteHeulbrugstraat, klok 9 0, klok 16 0⟩ minuut =
      (decide (minuut + 180 < 540) || decide (1050 < minuut)) := rfl
  rw [h, Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
  show _ ↔ 360 ≤ minuut ∧ minuut ≤ 1050
  omega

/-! ## Marktverordening: straf -/

/-- Art. 18: geldboete van de tweede categorie of hechtenis van ten hoogste drie maanden. -/
@[artikel "18"]
def art18_straf : WetboekVanStrafrecht.Strafbedreiging where
  hechtenis := some (.maanden 3)
  geldboete := .categorie .tweede

/-- De strafbepaling blijft binnen art. 154 lid 1 Gemeentewet en benut het maximum. -/
theorem art18_binnenGemeentewet : art18_straf = Gemeentewet.art154_lid1_maximum ∧
    Gemeentewet.art154_lid1_toegestaan art18_straf = true := by decide

end Wetgeving.MarktverordeningNissewaard
