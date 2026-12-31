import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Basis.Besluit
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H6.Artikellijst
import Wetgeving.Gemeente.Nissewaard.NadereRegelsStandplaatsenNissewaard.H01.Standplaatsen

/-!
# Hoofdstuk 1 — APV 1:4 t/m 1:7: de verleende vergunning of ontheffing

Brontekst: `bron/tekst/H1.md`, artikelen 1:4 (voorschriften en beperkingen), 1:5 (persoonlijk
karakter), 1:6 (intrekking of wijziging) en 1:7 (termijnen).

Waar 1:2 en 1:8 over de **aanvraag** gaan, gaan deze artikelen over de **verleende** vergunning
of ontheffing. We modelleren die als `Vergunning P B`, met `P` het type personen en `B` het type
belangen. De belangen zijn die "in verband waarmee de vergunning of ontheffing is vereist"
(1:4 lid 1, 1:6 lid 1 onder b); welke dat zijn, bepaalt het bijzondere artikel dat de vergunning
eist (bijv. 2:25 evenementen: openbare orde, veiligheid, …).
-/

namespace Wetgeving.APVNissewaard2020.H1

open Wetgeving.APVNissewaard2020

/-! ## Gemeenschappelijk -/

/-- De uitzondering voor de omgevingsvergunning, zoals die in 1:4 lid 3, 1:5 lid 2 en 1:6 lid 2
staat (en in 1:2 lid 3 voor de aanvraag). Of het een omgevingsvergunning is, volgt uit het Omgevingsbesluit. **Niet** in 1:7 en 1:8; zie bevinding 7. -/
def geenOmgevingsvergunning (grondslag : H6.ArtId) (planologisch : Bool) : Bool :=
  !isOmgevingsvergunning grondslag planologisch

/-- Een voorschrift of beperking verbonden aan een vergunning (1:4 lid 1), met de belangen
waartoe het strekt. -/
structure Voorschrift (B : Type) where
  omschrijving : String
  strektTot : List B
  deriving DecidableEq, Repr

/-- Een bij de vergunning gestelde periode voor gebruik gedurende die periode (1:6 lid 1 d). -/
structure Gebruiksperiode where
  begin : Dag
  einde : Dag
  deriving DecidableEq, Repr

/-- Een verleende vergunning of ontheffing. -/
structure Vergunning (P B : Type) where
  soort : Toestemming
  /-- Het APV-artikel op grond waarvan is verleend. Dat bepaalt of de vergunning persoonlijk is (1:5)
  en of zij een omgevingsvergunning is. -/
  grondslag : H6.ArtId
  /-- Alleen bij 2:11: ook een oud ruimtelijk plan eist een vergunning (zie `lokaleActiviteit`). -/
  planologisch : Bool := false
  houder : P
  /-- Dag van verlening. -/
  verleend : Dag
  /-- De belangen in verband waarmee de vergunning of ontheffing is vereist (volgt uit het
  bijzondere artikel). -/
  vereistVoor : List B
  /-- De verbonden voorschriften en beperkingen (1:4). -/
  voorschriften : List (Voorschrift B) := []
  /-- Een in de vergunning gestelde termijn (dagen na verlening) waarbinnen gebruik moet worden
  gemaakt (1:6 lid 1 onder d). -/
  gebruikstermijn : Option Nat := none
  /-- Een bij de vergunning bepaalde geldigheidsduur in dagen (1:7 lid 1). `none`: niets bepaald. -/
  geldigheidsduur : Option Nat := none
  /-- Gestelde periode voor gebruik gedurende die periode (1:6 lid 1 d).
  Een redelijke termijn is pas van toepassing als beide gebruikstermijnen ontbreken. -/
  gebruikGedurende : Option Gebruiksperiode := none
  deriving DecidableEq, Repr

variable {P B : Type}

/-! ## APV 1:4 Voorschriften en beperkingen -/

/-- APV 1:4 lid 3: "Dit artikel is niet van toepassing op een omgevingsvergunning." -/
@[artikel "1:4" 3]
def art1_4_vanToepassing (v : Vergunning P B) : Bool := geenOmgevingsvergunning v.grondslag v.planologisch

/-- APV 1:4 lid 1, tweede zin: voorschriften en beperkingen "strekken slechts tot bescherming van
het belang of de belangen in verband waarmee de vergunning of ontheffing is vereist".
Interpretatiekeuze: een voorschrift moet tot **minstens één** belang strekken (een voorschrift
zonder doel valt niet onder "strekken tot bescherming"), en **elk** belang waartoe het strekt moet
een vereist belang zijn. Zie bevinding 8. -/
@[artikel "1:4" 1]
def art1_4_lid1_voorschriftToegestaan (v : Vergunning P B) (vs : Voorschrift B) : Prop :=
  vs.strektTot ≠ [] ∧ ∀ b ∈ vs.strektTot, b ∈ v.vereistVoor

/-- APV 1:4 lid 1 en 3: als het artikel van toepassing is, moeten alle verbonden
voorschriften aan de belangenvoorwaarde van lid 1 voldoen. -/
@[artikel "1:4" 1]
def art1_4_lid1_voorschriftenRechtmatig (v : Vergunning P B) : Prop :=
  art1_4_vanToepassing v = true → ∀ vs ∈ v.voorschriften, art1_4_lid1_voorschriftToegestaan v vs

instance [DecidableEq B] (v : Vergunning P B) (vs : Voorschrift B) :
    Decidable (art1_4_lid1_voorschriftToegestaan v vs) := by
  unfold art1_4_lid1_voorschriftToegestaan; infer_instance
instance [DecidableEq B] (v : Vergunning P B) :
    Decidable (art1_4_lid1_voorschriftenRechtmatig v) := by
  unfold art1_4_lid1_voorschriftenRechtmatig; infer_instance

/-- APV 1:4 lid 2: de houder is verplicht de voorschriften en beperkingen na te komen. De houder
is in overtreding als het artikel geldt (lid 3) en een voorschrift niet wordt nageleefd.
`nageleefd` is een feitelijke vaststelling. -/
@[artikel "1:4" 2]
def art1_4_lid2_inOvertreding (v : Vergunning P B) (nageleefd : Voorschrift B → Prop) : Prop :=
  art1_4_vanToepassing v = true ∧ ∃ vs ∈ v.voorschriften, ¬ nageleefd vs

/-- APV 1:4 lid 1: een voorschrift dat (ook) een ander belang dient dan waarvoor de vergunning
vereist is, is niet toegestaan. -/
theorem art1_4_lid1_vreemd_belang (v : Vergunning P B) (vs : Voorschrift B) (b : B)
    (hb : b ∈ vs.strektTot) (hn : b ∉ v.vereistVoor) :
    ¬ art1_4_lid1_voorschriftToegestaan v vs :=
  fun ⟨_, h⟩ => hn (h b hb)

/-- APV 1:4 lid 2: zonder voorschriften kan de houder lid 2 niet overtreden. -/
theorem art1_4_lid2_zonder_voorschriften (v : Vergunning P B) (n : Voorschrift B → Prop)
    (h : v.voorschriften = []) : ¬ art1_4_lid2_inOvertreding v n := by
  intro ⟨_, vs, hvs, _⟩
  rw [h] at hvs
  cases hvs

/-- APV 1:4 lid 3: bij een omgevingsvergunning is er geen overtreding van 1:4 lid 2
(de voorschriften volgen dan uit de Omgevingswet). -/
theorem art1_4_niet_voor_omgevingsvergunning (v : Vergunning P B) (n : Voorschrift B → Prop)
    (h : isOmgevingsvergunning v.grondslag v.planologisch = true) : ¬ art1_4_lid2_inOvertreding v n := by
  intro ⟨ht, _⟩
  simp [art1_4_vanToepassing, geenOmgevingsvergunning, h] at ht

/-- Een verzonnen vergunning, vereist voor de belangen 0 en 1, met een voorschrift dat belang 1 dient en
een dat alleen belang 2 dient. Welke belangen een echte vergunning beschermt, volgt uit het bijzondere
artikel en 1:8. Het grondslagartikel (2:25) doet er hier niet toe. -/
def voorbeeldVergunning : Vergunning Nat Nat :=
  { soort := .vergunning, grondslag := ⟨2, 25, .geen⟩, houder := 7, verleend := 0,
    vereistVoor := [0, 1],
    voorschriften := [⟨"voorschrift voor belang 1", [1]⟩, ⟨"voorschrift voor belang 2", [2]⟩] }

example : art1_4_lid1_voorschriftToegestaan voorbeeldVergunning ⟨"voorschrift voor belang 1", [1]⟩ := by
  decide
example : ¬ art1_4_lid1_voorschriftenRechtmatig voorbeeldVergunning := by decide

/-- Eén voorschrift voor een vreemd belang maakt het geheel onrechtmatig, ook als de andere voorschriften kloppen.
Bij een omgevingsvergunning toetst 1:4 niet. -/
theorem art1_4_lid1_eenVreemdVoorschrift (v : Vergunning P B) (vs : Voorschrift B) (b : B)
    (hm : vs ∈ v.voorschriften) (hb : b ∈ vs.strektTot) (hn : b ∉ v.vereistVoor) :
    art1_4_lid1_voorschriftenRechtmatig v ↔ art1_4_vanToepassing v = false := by
  constructor
  · intro h
    cases ht : art1_4_vanToepassing v with
    | false => rfl
    | true => exact absurd (h ht vs hm) (art1_4_lid1_vreemd_belang v vs b hb hn)
  · intro h ht
    simp [h] at ht

/-- 1:4 lid 3, 1:5 lid 2 en 1:6 lid 2: een vergunning voor een uitweg (2:12) of om te kappen (4:11) is een
omgevingsvergunning, die voor een evenement (2:25) niet. Een weg opbreken (2:11) alleen als ook het
ruimtelijk plan een vergunning eist. -/
theorem art1_4_lid3_omgevingsvergunning :
    let geldt (g : H6.ArtId) (p : Bool) :=
      art1_4_vanToepassing { voorbeeldVergunning with grondslag := g, planologisch := p }
    geldt ⟨2, 25, .geen⟩ false = true ∧ geldt ⟨2, 12, .geen⟩ false = false ∧
    geldt ⟨4, 11, .geen⟩ false = false ∧ geldt ⟨2, 11, .geen⟩ false = true ∧
    geldt ⟨2, 11, .geen⟩ true = false := by decide

example : art1_4_lid1_voorschriftenRechtmatig
    { voorbeeldVergunning with grondslag := ⟨2, 12, .geen⟩ } := by decide

/-! ## APV 1:5 Persoonlijk karakter -/

/-- De APV-artikelen die een vergunning of ontheffing kennen. Alle zijn voor 1:5 nagelopen, met de
gevonden uitvoeringsbesluiten van Nissewaard. Geen enkel APV-artikel verklaart de vergunning
overdraagbaar.
* 3:3 lid 7 zegt zelf "niet overdraagbaar" (en 3:1 sluit 1:5 voor hoofdstuk 3 uit).
* 2:28i lid 2 geeft bij bedrijfsovername een tijdelijke toestemming; de rechtsopvolger vraagt zelf een
  vergunning aan.
* Art. 6 Beleidsregels APV Kamerverhuur 2022 (2:37b) zegt "persoons- en objectgebonden" en "niet
  overdraagbaar".
* Art. 8 Nadere regels standplaatsen Nissewaard 2023 (5:18) staat overdracht in bepaalde gevallen toe.
  Dat is de enige afwijking. -/
@[artikel "1:5"]
def art1_5_grondslagen : List H6.ArtId :=
  [⟨2, 6, .geen⟩, ⟨2, 9, .geen⟩, ⟨2, 10, .geen⟩, ⟨2, 11, .geen⟩, ⟨2, 12, .geen⟩,
   ⟨2, 25, .geen⟩, ⟨2, 28, .geen⟩, ⟨2, 29, .geen⟩, ⟨2, 37, .b⟩, ⟨2, 38, .a⟩, ⟨2, 39, .geen⟩,
   ⟨2, 45, .geen⟩, ⟨2, 60, .geen⟩, ⟨2, 64, .geen⟩, ⟨2, 73, .a⟩, ⟨2, 78, .geen⟩,
   ⟨3, 3, .geen⟩, ⟨4, 6, .geen⟩, ⟨4, 6, .c⟩, ⟨4, 11, .geen⟩, ⟨4, 18, .geen⟩, ⟨5, 2, .geen⟩,
   ⟨5, 3, .geen⟩, ⟨5, 6, .geen⟩, ⟨5, 7, .geen⟩, ⟨5, 8, .geen⟩, ⟨5, 11, .geen⟩, ⟨5, 13, .geen⟩,
   ⟨5, 15, .geen⟩, ⟨5, 18, .geen⟩, ⟨5, 23, .geen⟩, ⟨5, 33, .geen⟩, ⟨5, 34, .geen⟩, ⟨5, 36, .geen⟩]

/-- Alle grondslagen staan als geldend artikel in de APV. De ontheffing van 2:1 en de vergunning van 2:72 bestaan
sinds 19 december 2026 niet meer. -/
theorem art1_5_grondslagen_geldend : art1_5_grondslagen.all (fun a =>
    H6.artikelen.any fun i => i.id == a && i.status == .geldend) = true := by decide +kernel

/-- Per hoofdstuk zoveel als de tekst kent: zestien in hoofdstuk 2, één in hoofdstuk 3, vier in hoofdstuk 4 en dertien in hoofdstuk 5. -/
theorem art1_5_grondslagen_perHoofdstuk :
    [1, 2, 3, 4, 5, 6].map (fun h => (art1_5_grondslagen.filter (·.hoofdstuk == h)).length) = [0, 16, 1, 4, 13, 0] := by decide

/-- APV 1:5 lid 1, "tenzij bij of krachtens deze verordening anders is bepaald": het grondslagartikel, of
een besluit daarop, staat deze overdracht toe. Alleen art. 8 van de Nadere regels standplaatsen doet
dat. `overdracht`: het verzoek met de feiten van dat artikel, als dat er is. -/
@[artikel "1:5" 1]
def art1_5_andersBepaald (grondslag : H6.ArtId)
    (overdracht : Option Wetgeving.NadereRegelsStandplaatsenNissewaard.Art8_Overdracht) : Bool :=
  grondslag == ⟨5, 18, .geen⟩ &&
    overdracht.any Wetgeving.NadereRegelsStandplaatsenNissewaard.art8_overdraagbaar

/-- Geen ander artikel wijkt van 1:5 af. -/
theorem art1_5_alleen_standplaats (g : H6.ArtId) (hg : g ≠ ⟨5, 18, .geen⟩) (o) :
    art1_5_andersBepaald g o = false := by
  simp [art1_5_andersBepaald, hg]

/-- **Van alle vergunningen en ontheffingen in de APV kan er één op een ander overgaan: de standplaats.** Geen grondslag staat dubbel in de lijst. -/
theorem art1_5_enigeOverdraagbare (o : Wetgeving.NadereRegelsStandplaatsenNissewaard.Art8_Overdracht)
    (h : Wetgeving.NadereRegelsStandplaatsenNissewaard.art8_overdraagbaar o = true) :
    art1_5_grondslagen.filter (art1_5_andersBepaald · (some o)) = [⟨5, 18, .geen⟩] ∧ art1_5_grondslagen.eraseDups = art1_5_grondslagen := by
  refine ⟨?_, by decide +kernel⟩
  have : (fun g => art1_5_andersBepaald g (some o)) = (· == (⟨5, 18, .geen⟩ : H6.ArtId)) := by
    funext g; simp [art1_5_andersBepaald, h]
  rw [this]; decide +kernel

/-- APV 1:5 geldt niet voor een omgevingsvergunning (lid 2) en niet in hoofdstuk 3 (APV 3:1; daar geldt
3:3 lid 7). -/
@[artikel "1:5"]
def art1_5_vanToepassing (v : Vergunning P B) : Bool :=
  geenOmgevingsvergunning v.grondslag v.planologisch && v.grondslag.hoofdstuk != 3

/-- APV 1:5: is de vergunning persoonlijk ten aanzien van deze overdracht? `some true`: ja (lid 1);
`some false`: nee, "bij of krachtens deze verordening [is] anders bepaald"; `none`: het artikel is niet
van toepassing. -/
@[artikel "1:5"]
def art1_5_persoonlijk (v : Vergunning P B)
    (overdracht : Option Wetgeving.NadereRegelsStandplaatsenNissewaard.Art8_Overdracht := none) :
    Option Bool :=
  if art1_5_vanToepassing v then some (!art1_5_andersBepaald v.grondslag overdracht) else none

/-- APV 1:5: een persoonlijke vergunning kan volgens de toelichting niet op naam van een
andere houder komen. Dit predicaat geeft alleen de beperking uit 1:5 weer. -/
@[artikel "1:5"]
def art1_5_overdrachtToegestaan (v : Vergunning P B) (p : P)
    (overdracht : Option Wetgeving.NadereRegelsStandplaatsenNissewaard.Art8_Overdracht := none) :
    Prop :=
  art1_5_persoonlijk v overdracht = some true → p = v.houder

instance [DecidableEq P] (v : Vergunning P B) (p : P) (o) :
    Decidable (art1_5_overdrachtToegestaan v p o) := by
  unfold art1_5_overdrachtToegestaan; infer_instance

/-- APV 1:5 lid 1: een persoonlijke vergunning is niet overdraagbaar aan een ander. -/
theorem art1_5_lid1_geen_overdracht (v : Vergunning P B) (p : P) (o)
    (ht : art1_5_vanToepassing v = true) (hg : v.grondslag ≠ ⟨5, 18, .geen⟩)
    (hp : p ≠ v.houder) : ¬ art1_5_overdrachtToegestaan v p o := by
  intro h
  exact hp (h (by simp [art1_5_persoonlijk, ht, art1_5_alleen_standplaats _ hg]))

/-- Een standplaatsvergunning gaat bij overlijden op 5 januari 2024 over op een kind (eerste graad) dat dat
op tijd vraagt. Een buurman, een verzoek na meer dan drie maanden en dezelfde overgang van een
evenementenvergunning kunnen niet. -/
example :
    let v := { voorbeeldVergunning with grondslag := ⟨5, 18, .geen⟩ }
    let o : Wetgeving.NadereRegelsStandplaatsenNissewaard.Art8_Overdracht :=
      { aanleiding := .overlijden, gebeurtenis := ⟨2024, 1, 5⟩, aanvraag := ⟨2024, 2, 9⟩
        verkrijger := .verwant 1, persoon := ⟨true, ⟨1990, 1, 1⟩, true, true⟩ }
    art1_5_overdrachtToegestaan v 8 (some o) ∧
    ¬ art1_5_overdrachtToegestaan v 8 (some { o with verkrijger := .ander }) ∧
    ¬ art1_5_overdrachtToegestaan v 8 (some { o with aanvraag := ⟨2024, 4, 6⟩ }) ∧
    ¬ art1_5_overdrachtToegestaan v 8 ∧
    ¬ art1_5_overdrachtToegestaan voorbeeldVergunning 8 (some o) := by decide

/-- APV 1:5 lid 2: voor een omgevingsvergunning zegt 1:5 niets. -/
theorem art1_5_lid2_omgevingsvergunning (v : Vergunning P B)
    (h : isOmgevingsvergunning v.grondslag v.planologisch = true) : art1_5_persoonlijk v = none := by
  simp [art1_5_persoonlijk, art1_5_vanToepassing, geenOmgevingsvergunning, h]

/-! ## APV 1:6 Intrekking of wijziging -/

/-- De feiten en oordelen waar 1:6 lid 1 op steunt. Open normen zijn velden. -/
@[artikel "1:6"]
structure Art1_6_Feiten (B : Type) where
  /-- Onder a: ter verkrijging zijn onjuiste of onvolledige gegevens verstrekt. -/
  onjuisteGegevens : Prop
  /-- Onder b: na verlening zijn de omstandigheden of inzichten veranderd. -/
  veranderdNaVerlening : Prop
  /-- Onder b (open norm): intrekking of wijziging is daardoor noodzakelijk vanwege het belang of
  de belangen ter bescherming waarvan de vergunning is vereist. -/
  noodzakelijkVoorVereisteBelangen : Prop
  /-- Onder c: welke voorschriften (niet) worden nageleefd. -/
  nageleefd : Voorschrift B → Prop
  /-- Onder d: dag van het eerste gebruik, als er gebruik is gemaakt. -/
  eersteGebruik : Option Dag
  /-- Onder d (open norm): de redelijke termijn in dagen, bij het ontbreken van een gestelde
  termijn. -/
  redelijkeTermijn : Nat
  /-- Onder e: de houder verzoekt om intrekking of wijziging. -/
  verzoekHouder : Prop
  /-- Onder d: op deze dag is vastgesteld dat het vereiste gebruik ontbrak. -/
  geenGebruikOp : Dag → Prop := fun _ => False

/-- APV 1:6 lid 2: "Het eerste lid is niet van toepassing op een omgevingsvergunning." -/
@[artikel "1:6" 2]
def art1_6_vanToepassing (v : Vergunning P B) : Bool := geenOmgevingsvergunning v.grondslag v.planologisch

/-- APV 1:6 lid 1 onder d: de termijn waarbinnen gebruik moet beginnen, als die variant geldt. -/
@[artikel "1:6" 1]
def art1_6_gebruikstermijn (v : Vergunning P B) (f : Art1_6_Feiten B) : Nat :=
  v.gebruikstermijn.getD f.redelijkeTermijn

/-- APV 1:6 lid 1 onder d: op dag `nu` is de termijn verstreken zonder eerste gebruik op of
voor de einddag. Bij alleen een gestelde gebruiksperiode geldt de redelijke termijn niet. -/
@[artikel "1:6" 1]
def art1_6_geenTijdigGebruik (v : Vergunning P B) (f : Art1_6_Feiten B) (nu : Dag) : Prop :=
  let eind := v.verleend + art1_6_gebruikstermijn v f
  (v.gebruikstermijn.isSome = true ∨ v.gebruikGedurende = none) ∧
  eind < nu ∧ match f.eersteGebruik with
    | none => True
    | some d => eind < d

instance (v : Vergunning P B) (f : Art1_6_Feiten B) (nu : Dag) :
    Decidable (art1_6_geenTijdigGebruik v f nu) := by
  unfold art1_6_geenTijdigGebruik
  cases f.eersteGebruik <;> infer_instance

/-- **Noemt de vergunning geen termijn, dan geldt een redelijke**: wie daarna nog nooit gebruik maakte, kan haar kwijtraken. Noemt zij alleen
een periode waarin zij gebruikt moet worden, dan geldt die redelijke termijn niet. -/
theorem art1_6_d_redelijkeTermijn (v : Vergunning P B) (f : Art1_6_Feiten B) (nu : Dag) (hg : v.gebruikstermijn = none)
    (he : f.eersteGebruik = none) (hn : v.verleend + f.redelijkeTermijn < nu) :
    art1_6_geenTijdigGebruik v f nu ↔ v.gebruikGedurende = none := by
  simp [art1_6_geenTijdigGebruik, art1_6_gebruikstermijn, hg, he, hn]

/-- APV 1:6 lid 1 onder d: gedurende de gestelde periode is vereist gebruik uitgebleven.
De periode omvat beide grensdagen; alleen op voltooide dagen kan een ontbrekend gebruik
worden vastgesteld. Zie bevinding 11. -/
@[artikel "1:6" 1]
def art1_6_geenGebruikGedurende (v : Vergunning P B) (f : Art1_6_Feiten B) (nu : Dag) : Prop :=
  ∃ periode dag, v.gebruikGedurende = some periode ∧
    v.verleend ≤ dag ∧ periode.begin ≤ dag ∧ dag ≤ periode.einde ∧ dag < nu ∧ f.geenGebruikOp dag

/-- APV 1:6 lid 1: de gronden waarop de vergunning kan worden ingetrokken of gewijzigd. -/
@[artikel "1:6" 1]
inductive Art1_6_Grond (v : Vergunning P B) (f : Art1_6_Feiten B) (nu : Dag) : Prop where
  /-- a. ter verkrijging daarvan zijn onjuiste of onvolledige gegevens verstrekt. -/
  | a (h : f.onjuisteGegevens)
  /-- b. [op] grond van een verandering van omstandigheden of inzichten na verlening is
  intrekking of wijziging noodzakelijk vanwege de vereiste belangen. Beide nodig. -/
  | b (h₁ : f.veranderdNaVerlening) (h₂ : f.noodzakelijkVoorVereisteBelangen)
  /-- c. de verbonden voorschriften en beperkingen zijn of worden niet nagekomen. -/
  | c (vs : Voorschrift B) (hvs : vs ∈ v.voorschriften) (h : ¬ f.nageleefd vs)
  /-- d. geen gebruik binnen de toepasselijke termijn of gedurende de gestelde periode. -/
  | d (h : art1_6_geenTijdigGebruik v f nu ∨ art1_6_geenGebruikGedurende v f nu)
  /-- e. de houder verzoekt dit. -/
  | e (h : f.verzoekHouder)

/-- APV 1:6: de vergunning kan op dag `nu` worden ingetrokken of gewijzigd. -/
@[artikel "1:6"]
def art1_6_intrekbaar (v : Vergunning P B) (f : Art1_6_Feiten B) (nu : Dag) : Prop :=
  art1_6_vanToepassing v = true ∧ Art1_6_Grond v f nu

/-- APV 1:6 lid 2: een omgevingsvergunning kan niet op grond van 1:6 worden ingetrokken. -/
theorem art1_6_niet_voor_omgevingsvergunning (v : Vergunning P B) (f : Art1_6_Feiten B) (nu : Dag)
    (h : isOmgevingsvergunning v.grondslag v.planologisch = true) : ¬ art1_6_intrekbaar v f nu := by
  intro ⟨ht, _⟩
  simp [art1_6_vanToepassing, geenOmgevingsvergunning, h] at ht

/-- APV 1:4 lid 2 en 1:6 lid 1 onder c sluiten op elkaar aan: wie de voorschriften overtreedt
(1:4 lid 2), riskeert intrekking (1:6 lid 1 onder c). -/
theorem art1_6_lid1c_na_art1_4_lid2 (v : Vergunning P B) (f : Art1_6_Feiten B) (nu : Dag)
    (h : art1_4_lid2_inOvertreding v f.nageleefd) : art1_6_intrekbaar v f nu := by
  obtain ⟨ht, vs, hvs, hn⟩ := h
  exact ⟨ht, .c vs hvs hn⟩

/-- APV 1:6 lid 1 onder e: een verzoek van de houder is altijd voldoende (behalve bij een
omgevingsvergunning). -/
theorem art1_6_lid1e_verzoek_volstaat (v : Vergunning P B) (f : Art1_6_Feiten B) (nu : Dag)
    (hs : isOmgevingsvergunning v.grondslag v.planologisch = false) (h : f.verzoekHouder) : art1_6_intrekbaar v f nu := by
  refine ⟨?_, .e h⟩
  simp [art1_6_vanToepassing, geenOmgevingsvergunning, hs]

/-- APV 1:6 lid 1 onder d: is in de vergunning een termijn gesteld, dan doet de redelijke
termijn er niet toe. -/
theorem art1_6_lid1d_gestelde_termijn_gaat_voor (v : Vergunning P B) (f : Art1_6_Feiten B)
    (t : Nat) (h : v.gebruikstermijn = some t) : art1_6_gebruikstermijn v f = t := by
  simp [art1_6_gebruikstermijn, h]

/-- APV 1:6 lid 1 onder d: tijdig beginnen sluit de variant "binnen" uit. -/
theorem art1_6_lid1d_tijdig_gebruik (v : Vergunning P B) (f : Art1_6_Feiten B) (nu d : Dag)
    (hd : f.eersteGebruik = some d) (hbinnen : d ≤ v.verleend + art1_6_gebruikstermijn v f) :
    ¬ art1_6_geenTijdigGebruik v f nu := by
  unfold art1_6_geenTijdigGebruik
  rw [hd]
  intro ⟨_, _, h⟩
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h hbinnen)

/-- Feiten voor de voorbeelden: geen gebruik, redelijke termijn 90 dagen, verder niets. -/
def voorbeeldFeiten : Art1_6_Feiten Nat :=
  ⟨False, False, False, fun _ => True, none, 90, False, fun _ => False⟩

/-- Voorbeeld 1:6 lid 1 onder d: een vergunning met gestelde gebruikstermijn van 30 dagen, nooit
gebruikt: op dag 31 is grond d er, op dag 30 nog niet. -/
example : art1_6_geenTijdigGebruik { voorbeeldVergunning with gebruikstermijn := some 30 }
    voorbeeldFeiten 31 := by decide
example : ¬ art1_6_geenTijdigGebruik { voorbeeldVergunning with gebruikstermijn := some 30 }
    voorbeeldFeiten 30 := by decide
/-- Zonder gestelde termijn geldt de redelijke termijn (hier 90 dagen). -/
example : ¬ art1_6_geenTijdigGebruik voorbeeldVergunning voorbeeldFeiten 31 := by decide

/-- Tijdig begonnen, maar op dag 30 ontbrak het vereiste gebruik tijdens de gestelde periode. -/
example : art1_6_intrekbaar
    { voorbeeldVergunning with gebruikstermijn := some 10, gebruikGedurende := some ⟨10, 30⟩ }
    { voorbeeldFeiten with eersteGebruik := some 10, geenGebruikOp := (· = 30) } 31 := by
  exact ⟨rfl, .d (Or.inr ⟨⟨10, 30⟩, 30, rfl, by decide, by decide, by decide, by decide, rfl⟩)⟩

example : ¬ art1_6_geenTijdigGebruik
    { voorbeeldVergunning with gebruikGedurende := some ⟨100, 110⟩ } voorbeeldFeiten 91 := by
  decide

/-! ## APV 1:7 Termijnen -/

/-- De schaarste-situatie van APV 1:7 lid 2. -/
@[artikel "1:7"]
structure Art1_7_Schaarste where
  /-- Het aantal beschikbare vergunningen, als dat beperkt is. `none`: niet beperkt. -/
  beschikbaar : Option Nat
  /-- Het aantal mogelijke aanvragers (een schatting; open norm). -/
  mogelijkeAanvragers : Nat
  deriving DecidableEq, Repr

/-- APV 1:7 lid 2: "het aantal vergunningen of ontheffingen is beperkt en het aantal mogelijke
aanvragers [overtreft] het aantal beschikbare vergunningen of ontheffingen". -/
@[artikel "1:7" 2]
def art1_7_lid2_schaars (s : Art1_7_Schaarste) : Bool :=
  match s.beschikbaar with
  | none => false
  | some n => decide (n < s.mogelijkeAanvragers)

/-- Het oordeel of "de aard van de vergunning of ontheffing zich verzet" tegen gelding voor
onbepaalde tijd (1:7 lid 1, open norm). Lid 2 bindt dat oordeel: bij schaarste verzet de aard
zich "in ieder geval". -/
@[artikel "1:7"]
structure Art1_7_Oordeel (s : Art1_7_Schaarste) where
  aardVerzetZich : Prop
  lid2 : art1_7_lid2_schaars s = true → aardVerzetZich

/-- APV 1:7 lid 1: de vergunning geldt voor onbepaalde tijd, "tenzij bij de vergunning of
ontheffing anders is bepaald of de aard van de vergunning of ontheffing zich daartegen verzet". -/
@[artikel "1:7" 1]
def art1_7_onbepaaldeTijd (v : Vergunning P B) {s : Art1_7_Schaarste} (o : Art1_7_Oordeel s) :
    Prop :=
  v.geldigheidsduur = none ∧ ¬ o.aardVerzetZich

/-- APV 1:7 lid 1: de laatste dag van gelding, als die bij de vergunning is bepaald. -/
@[artikel "1:7" 1]
def art1_7_geldigTot (v : Vergunning P B) : Option Dag :=
  v.geldigheidsduur.map (v.verleend + ·)

/-- APV 1:7 lid 2: een schaarse vergunning geldt nooit voor onbepaalde tijd. -/
theorem art1_7_lid2_schaars_niet_onbepaald (v : Vergunning P B) (s : Art1_7_Schaarste)
    (o : Art1_7_Oordeel s) (h : art1_7_lid2_schaars s = true) : ¬ art1_7_onbepaaldeTijd v o :=
  fun ⟨_, hn⟩ => hn (o.lid2 h)

/-- APV 1:7 lid 1: is bij de vergunning een duur bepaald, dan geldt zij niet voor onbepaalde tijd,
en de einddatum is bekend. -/
theorem art1_7_lid1_bepaalde_duur (v : Vergunning P B) {s : Art1_7_Schaarste}
    (o : Art1_7_Oordeel s) (n : Nat) (h : v.geldigheidsduur = some n) :
    ¬ art1_7_onbepaaldeTijd v o ∧ art1_7_geldigTot v = some (v.verleend + n) := by
  refine ⟨fun ⟨h', _⟩ => ?_, by simp [art1_7_geldigTot, h]⟩
  rw [h] at h'; cases h'

/-- APV 1:7: een **leemte**. Verzet de aard zich tegen onbepaalde tijd (bijv. door schaarste,
lid 2), maar is bij de vergunning geen duur bepaald, dan geldt de vergunning niet voor onbepaalde
tijd én is er geen einddatum. Het artikel zegt niet hoe lang zij dan wel geldt. Zie bevinding 10. -/
theorem art1_7_leemte :
    ∃ (v : Vergunning Nat Nat) (s : Art1_7_Schaarste) (o : Art1_7_Oordeel s),
      ¬ art1_7_onbepaaldeTijd v o ∧ art1_7_geldigTot v = none :=
  ⟨voorbeeldVergunning, ⟨some 3, 5⟩, ⟨True, fun _ => trivial⟩,
    fun ⟨_, h⟩ => h trivial, rfl⟩

/-- Voorbeeld 1:7 lid 2: 3 standplaatsvergunningen, 5 mogelijke aanvragers: schaars.
Bij 5 vergunningen en 5 aanvragers niet ("overtreft" is strikt). -/
example : art1_7_lid2_schaars ⟨some 3, 5⟩ = true := by decide
example : art1_7_lid2_schaars ⟨some 5, 5⟩ = false := by decide
example : art1_7_lid2_schaars ⟨none, 1000⟩ = false := by decide

end Wetgeving.APVNissewaard2020.H1
