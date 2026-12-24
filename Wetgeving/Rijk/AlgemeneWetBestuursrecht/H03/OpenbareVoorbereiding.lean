import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.BeschikkingVanRechtswege
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.Termijnen
import Wetgeving.Rijk.Bekendmakingswet.H01.Kennisgeving

/-!
# Awb, afdeling 3.4 (art. 3:10–3:18): uniforme openbare voorbereidingsprocedure

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

Alle dagen lopen op de echte kalender; de Algemene termijnenwet is al verwerkt.
-/

namespace Wetgeving.Awb

open Wetgeving.Bekendmakingswet (Lichaam Kennisgeving art12_kennisgegeven art14_eersteDag)
open Wetgeving.AlgemeneTermijnenwet (einddag)
open Wetgeving.Kalender (datumVan)

/-! ## Toepassing -/

/-- Art. 3:10 lid 1 en 2: geldt afdeling 3.4? `bepaald`: een wettelijk voorschrift of besluit van het bestuursorgaan
verklaart haar van toepassing. Bij de afwijzing van een aanvraag tot intrekking of wijziging van een besluit is dat niet
genoeg; dan moet ook dat zelf zijn bepaald (`ookBijAfwijzing`). -/
@[artikel "3:10" 1, artikel "3:10" 2]
def art3_10_vanToepassing (bepaald afwijzingIntrekkingOfWijziging ookBijAfwijzing : Bool) : Bool :=
  if afwijzingIntrekkingOfWijziging then ookBijAfwijzing else bepaald

/-- Art. 3:10 lid 3: afdeling 4.1.1 (de aanvraag) geldt voor beschikkingen op aanvraag, en ook voor andere besluiten op
aanvraag die met afdeling 3.4 zijn voorbereid. -/
@[artikel "3:10" 3]
def art3_10_lid3_afdeling4_1_1 (opAanvraag beschikking afdeling3_4 : Bool) : Bool :=
  opAanvraag && (beschikking || afdeling3_4)

/-- Art. 3:10 lid 4: paragraaf 4.1.3.3 (beschikking van rechtswege) geldt niet als afdeling 3.4 van toepassing is, ook
niet als een wettelijk voorschrift haar aanwijst. -/
@[artikel "3:10" 4]
def art3_10_lid4_fictie (aangewezen afdeling3_4 : Bool) : Bool := aangewezen && !afdeling3_4

/-- Met afdeling 3.4 ontstaat dus nooit een beschikking van rechtswege, hoe laat het besluit ook komt. -/
theorem art3_10_lid4_nooitVanRechtswege (aangewezen : Bool) (uiterste nu : Dag) (b : Option Dag) :
    art4_20b_beschikking (art3_10_lid4_fictie aangewezen true) uiterste nu b = none := by
  simp [art4_20b_beschikking, art3_10_lid4_fictie]

/-! ## Stukken, kennisgeving en toezending -/

/-- Een stuk dat op het ontwerp betrekking heeft (art. 3:11 en 3:14). -/
@[artikel "3:11"]
structure Art3_11_Stuk where
  /-- Lid 1: redelijkerwijs nodig voor een beoordeling van het ontwerp; bij art. 3:14: nieuw en relevant. -/
  nodig : Bool
  /-- Lid 1, slot: een wettelijk voorschrift eist mededeling volgens art. 12 Bekendmakingswet. -/
  mededelingVoorgeschreven : Bool := false
  /-- Lid 2: art. 5.1 Wet open overheid staat, overeenkomstig toegepast, aan inzage in de weg. -/
  wooUitzondering : Bool := false
  terInzage : Bool
  /-- Lid 2: er is meegedeeld dat het stuk niet ter inzage ligt. -/
  weglatingMeegedeeld : Bool := false
  deriving DecidableEq, Repr

vereist WetOpenOverheid art "5.1" voor Art3_11_Stuk omdat "art. 3:11 lid 2: van overeenkomstige toepassing"

/-- Art. 3:11 lid 1 en 2: het stuk ligt ter inzage of mag ontbreken. -/
@[artikel "3:11" 1, artikel "3:11" 2]
def Art3_11_Stuk.inOrde (s : Art3_11_Stuk) : Bool :=
  if s.wooUitzondering then !s.terInzage && s.weglatingMeegedeeld
  else !s.nodig || s.mededelingVoorgeschreven || s.terInzage

/-- Art. 3:11 en 3:14: alle stukken zijn in orde, ook die waarmee het bestuursorgaan de terinzagelegging aanvult. -/
@[artikel "3:11", artikel "3:14" 1, artikel "3:14" 2]
def art3_11_14_stukkenInOrde (stukken aanvullingen : List Art3_11_Stuk) : Bool :=
  (stukken ++ aanvullingen).all (·.inOrde)

/-- Wat de kennisgeving, en bij art. 3:13 de toezending, vermeldt. -/
@[artikel "3:12" 2]
structure Art3_12_Inhoud where
  /-- a: wie zienswijzen naar voren kunnen brengen. -/
  wie : Bool
  /-- b: hoe dat kan. -/
  hoe : Bool
  /-- c: de termijn waarbinnen het besluit zal worden genomen. -/
  beslistermijn : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:12 lid 2: de beslistermijn hoeft er alleen in als die volgens art. 3:18 lid 2 is verlengd. -/
@[artikel "3:12" 2]
def Art3_12_Inhoud.volledig (i : Art3_12_Inhoud) (verlengd : Bool) : Bool :=
  i.wie && i.hoe && (!verlengd || i.beslistermijn)

/-- Art. 3:13: is het besluit gericht tot belanghebbenden, dan krijgen zij, onder wie de aanvrager, het ontwerp vóór de
terinzagelegging, met de inhoud van art. 3:12 lid 2. `toegezonden` bevat per belanghebbende de dag van toezending. De dag
van de terinzagelegging zelf geldt hier nog als op tijd. -/
@[artikel "3:13" 1, artikel "3:13" 2]
def art3_13_voldaan (toegezonden : List (Option Dag)) (inhoud : Art3_12_Inhoud) (verlengd : Bool)
    (terInzage : Dag) : Bool :=
  toegezonden.isEmpty || (toegezonden.all (·.any (· ≤ terInzage)) && inhoud.volledig verlengd)

/-! ## De termijn voor zienswijzen -/

/-- De terinzagelegging van een ontwerp en de kennisgeving daarvan. -/
@[artikel "3:11", artikel "3:12"]
structure Terinzagelegging where
  lichaam : Lichaam
  /-- De dag waarop het ontwerp ter inzage is gelegd. -/
  dag : Dag
  kennisgeving : Kennisgeving
  inhoud : Art3_12_Inhoud
  /-- De beslistermijn is volgens art. 3:18 lid 2 verlengd. -/
  verlengd : Bool := false
  /-- Art. 3:16 lid 1: de termijn in weken die een wettelijk voorschrift bepaalt. -/
  wettelijkeWeken : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 3:12: de kennisgeving voldoet aan art. 12 Bekendmakingswet en aan lid 2. -/
@[artikel "3:12" 1, artikel "3:12" 2]
def Terinzagelegging.kennisgevingJuist (t : Terinzagelegging) : Bool :=
  art12_kennisgegeven t.lichaam t.kennisgeving && t.inhoud.volledig t.verlengd

/-- Art. 3:12 lid 1: de kennisgeving gaat aan de terinzagelegging vooraf. Dezelfde dag telt hier nog als "voorafgaand";
een strengere lezing eist een eerdere dag. -/
@[artikel "3:12" 1]
def Terinzagelegging.kennisgevingVooraf (t : Terinzagelegging) : Bool := t.kennisgeving.plaatsing.datum ≤ t.dag

/-- Art. 3:16 lid 1: zes weken, tenzij een wettelijk voorschrift een langere termijn bepaalt. Een kortere heeft volgens
deze bepaling geen effect; of een latere bijzondere wet haar opzijzet, blijft buiten beschouwing. -/
@[artikel "3:16" 1]
def art3_16_lid1_weken (wettelijkeWeken : Option Nat) : Nat := max 6 (wettelijkeWeken.getD 6)

/-- Art. 3:16 lid 2 met art. 14 Bekendmakingswet: de eerste dag van de termijn. Dat is de dag waarop het ontwerp ter
inzage ligt én daarvan kennis is gegeven. Bij een onjuiste kennisgeving is de termijn niet begonnen (`none`). -/
@[artikel "3:16" 2]
def Terinzagelegging.eersteDag (t : Terinzagelegging) : Option Dag :=
  art14_eersteDag t.dag (if t.kennisgevingJuist then some t.kennisgeving.plaatsing.datum else none)

/-- Art. 3:16 lid 1 en 2: de laatste dag voor zienswijzen, en voor adviezen als bedoeld in afdeling 3.3. Anders dan bij
bezwaar (art. 6:8) telt de begindag zelf mee, dus de termijn begint op de dag na `eersteDag - 1`. Zo lang liggen ook de
stukken ter inzage (art. 3:11 lid 3 en 3:14 lid 2). -/
@[artikel "3:16" 1, artikel "3:16" 2, artikel "3:11" 3, artikel "3:14" 2]
def Terinzagelegging.laatsteDag (t : Terinzagelegging) : Option Dag :=
  t.eersteDag.bind fun d => einddag (d - 1) (.weken (art3_16_lid1_weken t.wettelijkeWeken))

/-- Zonder juiste kennisgeving loopt de zienswijzentermijn niet, en eindigt zij dus ook niet. -/
theorem art3_16_zonderJuisteKennisgeving (t : Terinzagelegging) (h : t.kennisgevingJuist = false) :
    t.laatsteDag = none := by
  simp [Terinzagelegging.laatsteDag, Terinzagelegging.eersteDag, art14_eersteDag, h]

/-- De termijn is nooit korter dan zes weken. -/
theorem art3_16_minstensZesWeken (w : Option Nat) : 6 ≤ art3_16_lid1_weken w := Nat.le_max_left _ _

/-! ## Zienswijzen -/

/-- Art. 3:15 lid 1 en 2: belanghebbenden kunnen een zienswijze geven, en anderen als een wettelijk voorschrift of het
bestuursorgaan dat bepaalt. -/
@[artikel "3:15" 1, artikel "3:15" 2]
def art3_15_magZienswijze (belanghebbende opengesteldVoorAnderen : Bool) : Bool :=
  belanghebbende || opengesteldVoorAnderen

/-- Art. 3:15 lid 1: naar keuze schriftelijk of mondeling. -/
@[artikel "3:15" 1]
inductive Zienswijze where
  | schriftelijk (i : Indiening)
  /-- Art. 3:17: van een mondelinge zienswijze wordt een verslag gemaakt. -/
  | mondeling (dag : Dag) (verslag : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:16: is de zienswijze op tijd? Voor schriftelijke zienswijzen gelden art. 6:9, 6:10 en 6:15 overeenkomstig
(lid 3); wat te vroeg is, telt mee als het ontwerp er al was of de indiener dat redelijkerwijs kon menen. Voor mondelinge
zienswijzen geldt alleen de termijn zelf. Geef bij indiening bij een onbevoegd orgaan de dag van
`art6_15_lid3_dagVanIndiening` als ontvangst op. -/
@[artikel "3:16" 1, artikel "3:16" 3]
def art3_16_tijdig (eersteDag laatsteDag : Dag) (ontwerpGereed konDatMenen : Bool) : Zienswijze → Bool
  | .schriftelijk i => art6_10_nietTeVroeg eersteDag i ontwerpGereed konDatMenen && art6_9_tijdig laatsteDag i
  | .mondeling d _ => decide (eersteDag ≤ d) && decide (d ≤ laatsteDag)

/-- Art. 3:17: van elke mondelinge zienswijze is een verslag gemaakt. -/
@[artikel "3:17"]
def art3_17_verslagen (l : List Zienswijze) : Bool :=
  l.all fun | .mondeling _ v => v | .schriftelijk _ => true

/-- Een brief die op de laatste dag is gepost, kan een week later nog op tijd zijn. Wie dan pas mondeling reageert, is te
laat. -/
theorem art3_16_postruimte (e l : Dag) (h : e ≤ l) (g m v : Bool) :
    art3_16_tijdig e l g m (.schriftelijk ⟨l + 7, some l⟩) = true ∧
      art3_16_tijdig e l g m (.mondeling (l + 7) v) = false := by
  have h1 : e ≤ l + 7 := Nat.le_trans h (Nat.le_add_right _ _)
  simp [art3_16_tijdig, art6_10_nietTeVroeg, art6_9_tijdig, weken, h1]

/-- Wie zo nodig mag reageren op de zienswijzen van anderen (art. 3:15 lid 3 en 4). -/
@[artikel "3:15" 3, artikel "3:15" 4]
inductive Art3_15_Reageerder where
  /-- Lid 3: bij een besluit op aanvraag. -/
  | aanvrager
  /-- Lid 4: degene tot wie het te wijzigen of in te trekken besluit is gericht. -/
  | houderBestaandBesluit
  deriving DecidableEq, Repr

/-- Art. 3:15 lid 3 en 4: aan wie het bestuursorgaan zo nodig gelegenheid tot reageren geeft. `nodig` is een oordeel van
het bestuursorgaan. -/
@[artikel "3:15" 3, artikel "3:15" 4]
def art3_15_reactie (opAanvraag wijzigingOfIntrekking nodig : Bool) : Art3_15_Reageerder → Bool
  | .aanvrager => opAanvraag && nodig
  | .houderBestaandBesluit => wijzigingOfIntrekking && nodig

/-! ## De beslistermijn -/

/-- Het soort besluit, voor art. 3:18 lid 3. -/
@[artikel "3:18" 3]
inductive Art3_18_Besluit where
  /-- a: intrekking van een besluit. -/
  | intrekking
  /-- b: wijziging van een besluit. `aanvraagDoorAnder`: de aanvraag komt niet van degene tot wie dat besluit is
  gericht. -/
  | wijziging (aanvraagDoorAnder : Bool)
  | ander
  deriving DecidableEq, Repr

/-- Art. 3:18 lid 2: een besluit om de termijn te verlengen. -/
@[artikel "3:18" 2]
structure Art3_18_Verlenging where
  genomen : Dag
  /-- De redelijke termijn waarmee wordt verlengd, in weken. Wat redelijk is, is een open norm. -/
  weken : Nat
  ingewikkeldOfOmstreden : Bool
  /-- De aanvrager kon vooraf zijn zienswijze over de verlenging geven. -/
  aanvragerGehoord : Bool
  deriving DecidableEq, Repr

/-- Art. 3:18 lid 2: de verlenging is geldig: het onderwerp is zeer ingewikkeld of omstreden, de aanvrager is gehoord, en
zij is genomen binnen acht weken na ontvangst en vóór de terinzagelegging. -/
@[artikel "3:18" 2]
def Art3_18_Verlenging.geldig (v : Art3_18_Verlenging) (ontvangen terInzage : Dag) : Bool :=
  v.ingewikkeldOfOmstreden && v.aanvragerGehoord && decide (v.genomen < terInzage) &&
    (einddag ontvangen (.weken 8)).any (v.genomen ≤ ·)

/-- Art. 3:18 lid 1 en 2: zes maanden na ontvangst van de aanvraag, zo nodig verlengd. -/
@[artikel "3:18" 1, artikel "3:18" 2]
def art3_18_lid1_2_uitersteDag (ontvangen terInzage : Dag) (v : Option Art3_18_Verlenging) : Option Dag :=
  (einddag ontvangen (.maanden 6)).map fun d =>
    match v with
    | some v => if v.geldig ontvangen terInzage then d + weken v.weken else d
    | none => d

/-- Art. 3:18: de laatste dag om te beslissen; `none` als het artikel geen termijn geeft. `aanvraag` is de dag van
ontvangst van een aanvraag. `eindeZonderZienswijzen` is de laatste dag voor zienswijzen, als er geen naar voren zijn
gebracht (lid 4). Dat lid wijkt af van lid 1 en 3 en gaat dus voor.

Gekozen lezing: lid 3 onder a geldt ook voor een ambtshalve intrekking, en lid 4 voor elk besluit. Een andere lezing
beperkt beide tot besluiten op aanvraag, omdat lid 1, waarvan zij afwijken, alleen daarover gaat. -/
@[artikel "3:18" 1, artikel "3:18" 2, artikel "3:18" 3, artikel "3:18" 4]
def art3_18_uitersteDag (b : Art3_18_Besluit) (aanvraag : Option Dag) (terInzage : Dag)
    (verlenging : Option Art3_18_Verlenging) (eindeZonderZienswijzen : Option Dag) : Option Dag :=
  match eindeZonderZienswijzen, b with
  | some e, _ => einddag e (.weken 4)
  | none, .intrekking | none, .wijziging true => einddag terInzage (.weken 12)
  | none, _ => aanvraag.bind fun o => art3_18_lid1_2_uitersteDag o terInzage verlenging

/-- Art. 3:18 lid 4, eerste zin: zonder zienswijzen deelt het bestuursorgaan dat zo spoedig mogelijk mee in het blad van
art. 3:12 lid 1. -/
@[artikel "3:18" 4]
def art3_18_lid4_mededelingInOrde (l : Lichaam) (zienswijzen : List Zienswijze)
    (mededeling : Option Bekendmakingswet.Plaatsing) : Bool :=
  !zienswijzen.isEmpty || mededeling.any fun p => Bekendmakingswet.art12_blad l == some p.blad

/-- Voor een ambtshalve besluit dat geen intrekking is, geeft art. 3:18 geen beslistermijn als er zienswijzen zijn. -/
theorem art3_18_ambtshalveGeenTermijn (terInzage : Dag) (v : Option Art3_18_Verlenging) :
    art3_18_uitersteDag .ander none terInzage v none = none := rfl

/-! ## Voorbeeld op de kalender -/

/-- Een gemeente legt op donderdag 1 februari 2024 een ontwerp ter inzage en geeft daar op 31 januari kennis van. -/
private def voorbeeld : Terinzagelegging where
  lichaam := .gemeente
  dag := Datum.nr ⟨2024, 2, 1⟩
  kennisgeving := ⟨⟨.gemeenteblad, Datum.nr ⟨2024, 1, 31⟩⟩, true, true⟩
  inhoud := { wie := true, hoe := true }

set_option maxRecDepth 8000 in
/-- Zienswijzen kunnen tot en met woensdag 13 maart 2024. -/
example : voorbeeld.laatsteDag.map datumVan = some (⟨2024, 3, 13⟩ : Datum) := by decide

set_option maxRecDepth 8000 in
/-- Bevinding: lid 4 kan de termijn ook verlengen. Een aanvraag van 1 september
2023 moet volgens lid 1 uiterlijk op 1 maart 2024 zijn afgehandeld. Zijn er op het ontwerp van 1 februari geen
zienswijzen gekomen, dan geeft lid 4 tot en met 10 april. -/
theorem art3_18_lid4_kanLater :
    (art3_18_uitersteDag .ander (some (Datum.nr ⟨2023, 9, 1⟩)) voorbeeld.dag none none).map datumVan =
        some (⟨2024, 3, 1⟩ : Datum) ∧
      (art3_18_uitersteDag .ander (some (Datum.nr ⟨2023, 9, 1⟩)) voorbeeld.dag none voorbeeld.laatsteDag).map
        datumVan = some (⟨2024, 4, 10⟩ : Datum) := by decide

end Wetgeving.Awb
