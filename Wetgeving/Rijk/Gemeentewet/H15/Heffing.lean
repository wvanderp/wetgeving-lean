import Wetgeving.Rijk.Gemeentewet.H01.Begripsbepalingen
import Wetgeving.Rijk.Gemeentewet.H15.Belastingen
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Vormen

/-!
# Gemeentewet, hoofdstuk XV: heffing (art. 230–233a, 236–239, 242 en 246a)

Bron: BWBR0005416, toestand 1 oktober 2026.
<https://wetten.overheid.nl/BWBR0005416/2026-10-01>
-/

namespace Wetgeving.Gemeentewet

/-! ## Wijze van heffing (art. 230, 233 en 233a) -/

/-- Art. 230 onder b en 233: hoe een belasting wordt geheven. -/
@[artikel "230", artikel "233"]
inductive Heffingswijze where
  | aanslag | voldoeningOpAangifte | afdrachtOpAangifte
  /-- Art. 230 onder b: "op andere wijze", bijvoorbeeld met een nota of een kaartje. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 230 onder a: "Algemene wet" is hier de Algemene wet inzake rijksbelastingen, niet de Algemene wet bestuursrecht. -/
@[artikel "230"]
def art230_algemeneWet : Rijksbelastingregeling := .algemeneWet

/-- Art. 233: alles mag, behalve afdracht op aangifte (zoals bij de loonbelasting). -/
@[artikel "233"]
def Heffingswijze.toegestaan (w : Heffingswijze) : Bool := w != .afdrachtOpAangifte

/-- Art. 233a lid 1: bij heffing op andere wijze regelt de verordening zelf de wijze van heffen en van bekendmaken. Het college kan alleen
over de uitvoering nadere regels geven, en alleen als de verordening dat bepaalt. -/
@[artikel "233a" 1]
def art233a_lid1_inOrde (w : Heffingswijze) (wijzeInVerordening bekendmakingInVerordening nadereRegels delegatie : Bool) : Bool :=
  w != .andere || (wijzeInVerordening && bekendmakingInVerordening && (!nadereRegels || delegatie))

/-- Art. 233a lid 2 onder c: de dag die als dagtekening van het aanslagbiljet geldt: die van de schriftelijke kennisgeving, of anders de dag
waarop het bedrag ter kennis is gebracht. -/
@[artikel "233a" 2]
def art233a_dagtekening (schriftelijkeKennisgeving : Option Dag) (terKennisGebracht : Dag) : Dag :=
  schriftelijkeKennisgeving.getD terKennisGebracht

/-! ## Wie de rijksbelastingwetten hier uitvoert (art. 231 en 232) -/

/-- Art. 231 lid 2 onder a–f: de functionarissen uit de rijksbelastingwetten. -/
@[artikel "231" 2]
inductive Rijksorgaan where
  /-- Onder a: de Minister van Financiën, het bestuur van 's Rijksbelastingen of de directeur. -/
  | ministerBestuurOfDirecteur
  | functionaris (f : Rijksfunctionaris)
  | ambtenaarBelastingdienst | belastingdeurwaarder | tweedeKamer
  deriving DecidableEq, Repr

/-- Art. 231 lid 2: wie bij gemeentelijke belastingen in de plaats komt. -/
@[artikel "231" 2]
inductive GemeentelijkeFunctionaris where
  | orgaan (o : Orgaan)
  /-- Onder b en c: de heffings- of de invorderingsambtenaar. -/
  | belastingambtenaar (a : Belastingambtenaar)
  /-- Onder d: ambtenaren belast met heffing of invordering. -/
  | ambtenaren
  /-- Onder e: de aangewezen gemeenteambtenaar die als belastingdeurwaarder optreedt. -/
  | deurwaarder
  deriving DecidableEq, Repr

@[inherit_doc GemeentelijkeFunctionaris, artikel "231" 2]
def Rijksorgaan.gemeentelijk : Rijksorgaan → GemeentelijkeFunctionaris
  | .ministerBestuurOfDirecteur => .orgaan .college
  | .functionaris f => .belastingambtenaar (art231_lid2_ambtenaar f)
  | .ambtenaarBelastingdienst => .ambtenaren
  | .belastingdeurwaarder => .deurwaarder
  | .tweedeKamer => .orgaan .raad

/-- Elke rol blijft een eigen rol: twee rijksfunctionarissen worden nooit dezelfde gemeentelijke. De burgemeester komt niet voor. -/
theorem Rijksorgaan.gemeentelijk_verschillend (a b : Rijksorgaan) (h : a.gemeentelijk = b.gemeentelijk) : a = b := by
  cases a <;> cases b <;> simp_all [gemeentelijk]
  rename_i f g; cases f <;> cases g <;> simp_all [art231_lid2_ambtenaar]

theorem Rijksorgaan.nooitBurgemeester (a : Rijksorgaan) : a.gemeentelijk ≠ .orgaan .burgemeester := by cases a <;> simp [gemeentelijk]

/-- Art. 231 lid 3 en 4: hoe de rijksbelastingwetten verder worden gelezen. -/
@[artikel "231" 3, artikel "231" 4]
def art231_gelezenAls : String → String
  | "algemene maatregel van bestuur" | "ministeriële regeling" => "besluit van het college"
  | "de Staat" => "de gemeente"       -- lid 4: alleen in art. 24 van de Invorderingswet 1990
  | tekst => tekst

vereist Invorderingswet1990 art "24" voor art231_gelezenAls omdat "lid 4: verrekening, met de gemeente in plaats van de Staat"

/-- Art. 231 lid 5: staatssteun die uit een gemeentelijke belasting voortvloeit, wordt teruggevorderd als steun uit een rijksbelastingwet
als een Commissiebesluit daartoe verplicht. -/
@[artikel "231" 5]
def art231_lid5_terugvordering (commissiebesluitVerplicht uitGemeentelijkeBelasting : Bool) : Bool :=
  commissiebesluitVerplicht && uitGemeentelijkeBelasting

vereist WetTerugvorderingStaatssteun art "1" voor art231_lid5_terugvordering omdat "het Commissiebesluit"
vereist AlgemeneWetInzakeRijksbelastingen art "20a" voor art231_lid5_terugvordering omdat "de wijze van terugvorderen"

/-- Waar de aangewezen belastingambtenaar werkt (art. 232). -/
@[artikel "232"]
inductive Ambtenaarherkomst where
  | eigenGemeente
  /-- Lid 2: een andere gemeente; `beideColleges`: alle betrokken colleges besloten het. -/
  | andereGemeente (beideColleges : Bool)
  /-- Lid 4: een samenwerkingsverband van gemeenten; `bijRegeling`: bepaald bij of krachtens de regeling. -/
  | samenwerkingsverband (v : WetGemeenschappelijkeRegelingen.Vorm) (bijRegeling : Bool)
  deriving DecidableEq, Repr

/-- Art. 232 lid 2 en 4: mag deze ambtenaar als belastingambtenaar worden aangewezen? Lid 4 noemt het openbaar lichaam en de bedrijfsvoeringsorganisatie: de twee
vormen die rechtspersoon zijn (art. 8 Wet gemeenschappelijke regelingen). -/
@[artikel "232" 2, artikel "232" 4]
def Ambtenaarherkomst.toegestaan : Ambtenaarherkomst → Bool
  | .eigenGemeente => true
  | .andereGemeente b => b
  | .samenwerkingsverband v b => v.rechtspersoon && b

/-- Art. 232 lid 1, 3 en 5: wie een ander kan aanwijzen om aanslagbiljetten te versturen: het bestuur van de organisatie waar de
invorderingsambtenaar werkt. -/
@[artikel "232" 1, artikel "232" 3, artikel "232" 5]
def Ambtenaarherkomst.wijstVerzenderAan : Ambtenaarherkomst → Option String
  | .eigenGemeente => some "het college"
  | .andereGemeente _ => some "het college van de andere gemeente"
  | .samenwerkingsverband .openbaarLichaam _ => some "het dagelijks bestuur van het openbaar lichaam"
  | .samenwerkingsverband .bedrijfsvoeringsorganisatie _ => some "het bestuur van de bedrijfsvoeringsorganisatie"
  | .samenwerkingsverband _ _ => none

vereist Invorderingswet1990 art "8" lid 1 voor Ambtenaarherkomst.wijstVerzenderAan omdat "toezending of uitreiking van aanslagbiljetten"

/-- **Bij elke ambtenaar die mag worden aangewezen, kan iemand ook de verzender van de aanslagen aanwijzen.** Lid 1, 3 en 5 laten geen gat bij de
aanwijzingen van lid 2 en 4. -/
theorem Ambtenaarherkomst.verzender (h : Ambtenaarherkomst) (t : h.toegestaan = true) : h.wijstVerzenderAan.isSome = true := by
  cases h with
  | samenwerkingsverband v b => cases v <;> first | rfl | exact absurd t (by simp [toegestaan, WetGemeenschappelijkeRegelingen.Vorm.rechtspersoon])
  | _ => rfl

/-- **Een gemeenschappelijk orgaan kan geen belastingkantoor zijn**: het heeft geen eigen ambtenaren. Een openbaar lichaam kan het wel, als de regeling
dat bepaalt. -/
theorem Ambtenaarherkomst.gemeenschappelijkOrgaan (b : Bool) : (Ambtenaarherkomst.samenwerkingsverband .gemeenschappelijkOrgaan b).toegestaan = false ∧
    (Ambtenaarherkomst.samenwerkingsverband .openbaarLichaam b).toegestaan = b ∧ (Ambtenaarherkomst.samenwerkingsverband .bedrijfsvoeringsorganisatie b).toegestaan = b := by
  cases b <;> decide

/-! ## Welke artikelen niet gelden (art. 236 en 246a) -/

/-- Art. 236 lid 1, eerste volzin: hele artikelen van de Algemene wet inzake rijksbelastingen die bij heffing nooit gelden. -/
@[artikel "236" 1]
def art236_buitenToepassing : List String :=
  ["3", "3a", "37", "38", "39", "47a", "48", "52", "53", "54", "55", "62", "66a", "66b", "71", "76", "82", "84", "86", "87",
    "90", "91", "92", "93", "94", "95"]

/-- Art. 236 lid 1, eerste volzin: van deze artikelen vallen alleen enkele leden weg. -/
@[artikel "236" 1]
def art236_ledenBuitenToepassing : List (String × List Nat) := [("2", [4]), ("80", [2, 3, 4])]

/-- Art. 236 lid 1, tweede volzin: wat bij heffing op andere wijze bovendien wegvalt. -/
@[artikel "236" 1]
def art236_bovendienAndereWijze : List String := ["5", "6", "7", "8", "9", "12"]

/-- Art. 236 lid 1: geldt dit lid van de Algemene wet inzake rijksbelastingen bij de heffing? (Voor zover het artikel naar zijn inhoud past.) -/
@[artikel "236" 1]
def awrGeldt (w : Heffingswijze) (art : String) (lid : Nat) : Bool :=
  !art236_buitenToepassing.contains art && !art236_ledenBuitenToepassing.any (fun p => p.1 == art && p.2.contains lid) &&
    (w != .andere || (!art236_bovendienAndereWijze.contains art && !(art == "11" && lid == 2)))

vereist AlgemeneWetInzakeRijksbelastingen art "6" voor awrGeldt omdat "de aangifte, die bij heffing op andere wijze vervalt"
vereist AlgemeneWetInzakeRijksbelastingen art "52" voor awrGeldt omdat "de administratieplicht, die bij gemeentelijke belastingen niet geldt"

/-- Bij aanslag is er een aangifteplicht, bij heffing op andere wijze niet. Navordering of boetes die niet zijn genoemd blijven staan. -/
theorem aangifteplicht : awrGeldt .aanslag "8" 1 = true ∧ awrGeldt .andere "8" 1 = false ∧ awrGeldt .andere "11" 1 = true ∧
    awrGeldt .andere "11" 2 = false := by decide

/-- Art. 246a lid 1 onder a: artikelen die een algemene maatregel van bestuur alsnog van toepassing kan verklaren. -/
@[artikel "246a" 1]
def art246a_terugTeHalen : Rijksbelastingregeling → List String
  | .algemeneWet => ["48", "52", "53", "54", "55"]
  | .invorderingswet1990 => ["59", "62"]
  | .kostenwet => []

/-- Art. 246a is nodig: elk artikel dat het uit de Algemene wet noemt, is door art. 236 uitgezet. Voor een administratieplicht jegens de
gemeente is dus een algemene maatregel van bestuur vereist. -/
theorem art246a_herstelt236 : (art246a_terugTeHalen .algemeneWet).all art236_buitenToepassing.contains = true := by decide

/-- Art. 246a lid 2: zo'n regel noemt wie verplicht is en voor welke belasting; daarnaast, naar de aard van de verplichting, de gegevens of
het doel. -/
@[artikel "246a" 2]
def art246a_lid2_inOrde (wie belasting gegevensOfDoel : Bool) : Bool := wie && belasting && gegevensOfDoel

/-! ## Aangifte (art. 237 en 238) -/

/-- Hoe iemand aangifte doet (art. 237). -/
@[artikel "237"]
inductive Aangifte where
  /-- Lid 2: het uitgereikte biljet ingeleverd of toegezonden. -/
  | biljet (metBescheiden : Bool)
  /-- Lid 3: mondeling, op vordering. `ondertekeningGevorderd`, `ondertekend`: het relaas. -/
  | mondeling (gevorderd metBescheiden ondertekeningGevorderd ondertekend : Bool)
  deriving DecidableEq, Repr

/-- Art. 237 lid 2 en 3: de aangifte is gedaan. Weigert de aangever het gevorderde relaas te tekenen, dan geldt zij als niet gedaan. Op
verzoek van de belastingplichtige alleen kan het niet mondeling. Lid 5: de verordening kan van lid 1 en 2 afwijken (`afwijking`). -/
@[artikel "237" 1, artikel "237" 2, artikel "237" 3, artikel "237" 5]
def Aangifte.gedaan (a : Aangifte) (afwijking : Option Bool := none) : Bool :=
  match a with
  | .biljet b => afwijking.getD b
  | .mondeling gevorderd bescheiden teken getekend => gevorderd && bescheiden && (!teken || getekend)

vereist AlgemeneWetInzakeRijksbelastingen art "6" voor Aangifte.gedaan omdat "lid 1: uitnodiging tot het doen van aangifte"
vereist AlgemeneWetInzakeRijksbelastingen art "8" voor Aangifte.gedaan omdat "lid 2: het doen van aangifte"

/-- Zonder handtekening geen aangifte, wat er verder ook is verteld en overgelegd. -/
theorem Aangifte.nietOndertekend (g b : Bool) (v : Option Bool) : (Aangifte.mondeling g b true false).gedaan v = false := by
  simp [gedaan]

/-- Art. 237 lid 4 en 238: de termijn in dagen. `wettelijk`: de maand uit de Algemene wet. De verordening kan alleen korter zijn, en bij een
mondelinge aangifte kan de heffingsambtenaar nog korter gaan. Een langere termijn heeft geen effect. -/
@[artikel "237" 4, artikel "238" 1, artikel "238" 2]
def aangiftetermijn (wettelijk : Nat) (verordening : Option Nat) (ambtenaar : Option Nat) (mondeling : Bool) : Nat :=
  let regel := min wettelijk (verordening.getD wettelijk)
  if mondeling then min regel (ambtenaar.getD regel) else regel

vereist AlgemeneWetInzakeRijksbelastingen art "9" voor aangiftetermijn omdat "lid 1 en 3: de termijn bij aanslagbelastingen"
vereist AlgemeneWetInzakeRijksbelastingen art "10" lid 2 voor aangiftetermijn omdat "de termijn bij voldoening op aangifte"
vereist AlgemeneWetInzakeRijksbelastingen art "19" voor aangiftetermijn omdat "lid 1, 3 en 4: de betaaltermijn bij voldoening op aangifte"

/-- Het gemeentelijke recht kan de burger hier alleen minder tijd geven, nooit meer. -/
theorem aangiftetermijn_nooitLanger (w : Nat) (v a : Option Nat) (m : Bool) : aangiftetermijn w v a m ≤ w := by
  unfold aangiftetermijn; cases m <;> simp <;> omega

/-! ## Aanslagbiljet en aanvraag (art. 239 en 242) -/

/-- Een belastingaanslag, of bij heffing op andere wijze het gevorderde bedrag (art. 239 lid 2). -/
@[artikel "239" 1, artikel "239" 2]
structure Aanslag (P : Type) where
  belastingplichtige : P
  soort : Nat
  belasting : String
  deriving DecidableEq, Repr

/-- Art. 239 lid 1: aanslagen kunnen op één biljet als ze voor dezelfde persoon en van dezelfde soort zijn, ook bij verschillende belastingen. -/
@[artikel "239" 1, artikel "239" 2]
def art239_verenigbaar {P : Type} [DecidableEq P] (a b : Aanslag P) : Bool :=
  a.belastingplichtige == b.belastingplichtige && a.soort == b.soort

/-- Art. 242 lid 1 en 2: de laatste dag voor een aanvraag om vrijstelling, vermindering, ontheffing of teruggaaf: zes weken na de
omstandigheid, of na de dagtekening van het aanslagbiljet als dat toen nog niet was uitgereikt of verzonden. -/
@[artikel "242" 1, artikel "242" 2]
def art242_uiterlijk (omstandigheid : Dag) (biljet : Option (Dag × Dag)) : Option Dag :=
  match biljet with
  | some (uitgereikt, dagtekening) =>
    AlgemeneTermijnenwet.einddag (if omstandigheid < uitgereikt then dagtekening else omstandigheid) (.weken 6)
  | none => AlgemeneTermijnenwet.einddag omstandigheid (.weken 6)

/-- Wie op 10 januari verhuist en op 29 februari een aanslag krijgt, heeft tot 11 april; wie in april verhuist, zes weken vanaf dan. -/
example : let biljet := some (Datum.nr ⟨2024, 2, 29⟩, Datum.nr ⟨2024, 2, 29⟩)
    art242_uiterlijk (Datum.nr ⟨2024, 1, 10⟩) biljet = some (Datum.nr ⟨2024, 4, 11⟩) ∧
      art242_uiterlijk (Datum.nr ⟨2024, 4, 15⟩) biljet = some (Datum.nr ⟨2024, 5, 27⟩) := by decide +kernel

/-- Art. 242 lid 3: de heffingsambtenaar beslist, bij voor bezwaar vatbare beschikking. -/
@[artikel "242" 3]
def art242_lid3_beslisser : Belastingambtenaar := .heffing

end Wetgeving.Gemeentewet
