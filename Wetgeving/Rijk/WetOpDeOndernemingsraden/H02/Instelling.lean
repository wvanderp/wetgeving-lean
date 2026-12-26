import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H01.Begrippen

/-!
# Wet op de ondernemingsraden, hoofdstuk II (art. 2–5a): wanneer komt er een ondernemingsraad?

Bron: BWBR0002747, toestand van 18 februari 2023.
<https://wetten.overheid.nl/BWBR0002747/2023-02-18>
-/

namespace Wetgeving.WetOpDeOndernemingsraden

open Wetgeving.Kalender (jarenLater)

/-- Art. 2 lid 1: vanaf vijftig personen. Dezelfde grens geldt in art. 3, 4, 35b en 35c. -/
@[artikel "2" 1, artikel "3" 1, artikel "4" 1]
def grensOndernemingsraad : Nat := 50

/-! ## Ontheffing (art. 5) -/

/-- Waarover werknemers bij een ontheffing moeten worden geïnformeerd en geraadpleegd (art. 5 lid 6). -/
@[artikel "5" 6]
inductive Raadplegingsonderwerp where
  /-- a: activiteiten en economische situatie. -/
  | activiteiten
  /-- b: de werkgelegenheid. -/
  | werkgelegenheid
  /-- c: ingrijpende veranderingen voor de arbeidsorganisatie of de arbeidsovereenkomsten. -/
  | ingrijpendeBeslissingen
  deriving DecidableEq, Repr

/-- Art. 5 lid 6: over de activiteiten (a) hoeft de ondernemer alleen te informeren, over b en c ook te raadplegen. -/
@[artikel "5" 6]
def Raadplegingsonderwerp.raadpleging : Raadplegingsonderwerp → Bool
  | .activiteiten => false
  | .werkgelegenheid | .ingrijpendeBeslissingen => true

/-- Art. 5 lid 8 onder e: alleen over ingrijpende beslissingen is het doel een akkoord. -/
@[artikel "5" 8]
def Raadplegingsonderwerp.akkoordAlsDoel (o : Raadplegingsonderwerp) : Bool := o == .ingrijpendeBeslissingen

/-- De voorzieningen die de ondernemer voor één onderwerp trof (art. 5 lid 1, 7 en 8). -/
@[artikel "5" 7, artikel "5" 8]
structure Raadplegingsvoorziening where
  /-- Lid 7: tijdstip, wijze en inhoud maken adequate bestudering mogelijk (oordeel). -/
  informatieAdequaat : Bool
  /-- Lid 8 onder a en b: passend tijdstip, middelen en inhoud, op het relevante niveau (oordeel). -/
  passendOpJuistNiveau : Bool := false
  /-- Lid 8 onder c: op basis van de verstrekte informatie en van het advies van de werknemers. -/
  opBasisVanInformatieEnAdvies : Bool := false
  /-- Lid 8 onder d: zij kunnen samenkomen met de ondernemer en krijgen een gemotiveerd antwoord. -/
  samenkomstEnAntwoord : Bool := false
  /-- Lid 8 onder e: met het doel een akkoord te bereiken. -/
  gerichtOpAkkoord : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5 lid 6–8: de voorziening is genoeg voor dit onderwerp. -/
@[artikel "5" 1, artikel "5" 6, artikel "5" 7, artikel "5" 8]
def Raadplegingsvoorziening.voldoet (v : Raadplegingsvoorziening) (o : Raadplegingsonderwerp) : Bool :=
  v.informatieAdequaat &&
    (!o.raadpleging || (v.passendOpJuistNiveau && v.opBasisVanInformatieEnAdvies && v.samenkomstEnAntwoord)) &&
    (!o.akkoordAlsDoel || v.gerichtOpAkkoord)

/-- **Alleen informeren is te weinig.** Wie zijn personeel wel vertelt maar niet vraagt, voldoet alleen voor het eerste onderwerp. -/
theorem alleenInformeren (o : Raadplegingsonderwerp) : (Raadplegingsvoorziening.mk true false false false false).voldoet o = true ↔ o = .activiteiten := by
  cases o <;> decide

/-- Een ontheffing van de Sociaal-Economische Raad (art. 5 lid 1–3). -/
@[artikel "5" 1, artikel "5" 2]
structure Ontheffing where
  opVerzoekOndernemer : Bool
  schriftelijk : Bool
  /-- Lid 1: bijzondere omstandigheden staan een goede toepassing van de wet in de weg (oordeel). -/
  bijzondereOmstandigheden : Bool
  voorziening : Raadplegingsonderwerp → Raadplegingsvoorziening
  /-- Lid 2: de vakbonden van art. 9 lid 2 onder a konden worden gehoord. -/
  verenigingenGehoord : Bool
  van : Dag
  jaren : Nat

/-- Art. 5 lid 1: "ten hoogste vijf jaren". -/
@[artikel "5" 1]
def art5_lid1_maximumJaren : Nat := 5

/-- Art. 5 lid 1 en 2: de Raad kon deze ontheffing verlenen. -/
@[artikel "5" 1, artikel "5" 2]
def Ontheffing.verleenbaar (o : Ontheffing) : Bool :=
  o.opVerzoekOndernemer && o.schriftelijk && o.bijzondereOmstandigheden && o.verenigingenGehoord && decide (o.jaren ≤ art5_lid1_maximumJaren) &&
    [Raadplegingsonderwerp.activiteiten, .werkgelegenheid, .ingrijpendeBeslissingen].all fun x => (o.voorziening x).voldoet x

/-- Of er een ontheffing is of nog wordt gevraagd (art. 5 lid 1 en 4). -/
@[artikel "5" 1, artikel "5" 4]
inductive Ontheffingsstand where
  | geen
  /-- Lid 4: op het verzoek is nog niet onherroepelijk beslist. -/
  | verzoekLoopt
  | verleend (o : Ontheffing)

/-- Art. 5 lid 1 en 4: vrijgesteld op deze dag. -/
@[artikel "5" 1, artikel "5" 4]
def Ontheffingsstand.vrijOp (s : Ontheffingsstand) (d : Dag) : Bool :=
  match s with
  | .geen => false
  | .verzoekLoopt => true
  | .verleend o => o.verleenbaar && decide (o.van ≤ d) && decide (d < jarenLater o.van o.jaren)

/-- **Geen ontheffing zonder raadpleging.** Zijn er over ingrijpende beslissingen geen gesprekken met het personeel, gericht op een akkoord, dan kan de
Raad de ontheffing niet verlenen, hoe bijzonder de omstandigheden ook zijn. -/
theorem ontheffing_akkoord (o : Ontheffing) (h : (o.voorziening .ingrijpendeBeslissingen).gerichtOpAkkoord = false) (d : Dag) :
    (Ontheffingsstand.verleend o).vrijOp d = false := by
  simp [Ontheffingsstand.vrijOp, Ontheffing.verleenbaar, Raadplegingsvoorziening.voldoet, Raadplegingsonderwerp.akkoordAlsDoel, h]

/-! ## De plicht (art. 2 en 5a) -/

/-- Een vrijwillige ondernemingsraad (art. 5a lid 2). -/
@[artikel "5a" 2]
structure VrijwilligBesluit where
  /-- De dag waarop het besluit schriftelijk aan de bedrijfscommissie is meegedeeld; `none`: niet. -/
  meegedeeld : Option Dag
  deriving DecidableEq, Repr

/-- Een onderneming op één moment, voor zover hoofdstuk II en VA onderscheid maken. -/
@[artikel "2" 1, artikel "5a" 1, artikel "5a" 2]
structure Onderneming where
  /-- Het aantal personen dat er in de regel werkt (`werkzamePersonen`). -/
  personen : Nat
  /-- Art. 5a lid 1: een cao of een publiekrechtelijke regeling van arbeidsvoorwaarden verplicht tot een ondernemingsraad. -/
  caoVerplicht : Bool := false
  ontheffing : Ontheffingsstand := .geen
  vrijwillig : Option VrijwilligBesluit := none

/-- Waarom de wet op de ondernemingsraad van toepassing is (art. 2 en 5a). -/
@[artikel "2" 1, artikel "5a" 1, artikel "5a" 2]
inductive Instellingsgrond where
  /-- Art. 2 lid 1. -/
  | wet
  /-- Art. 5a lid 1. -/
  | cao
  /-- Art. 5a lid 2. -/
  | vrijwillig
  deriving DecidableEq, Repr

/-- Art. 2 lid 1 en 5: de wettelijke plicht op deze dag. -/
@[artikel "2" 1, artikel "5" 1, artikel "5" 4]
def Onderneming.wettelijkVerplicht (o : Onderneming) (d : Dag) : Bool := decide (grensOndernemingsraad ≤ o.personen) && !o.ontheffing.vrijOp d

/-- Art. 2, 5 en 5a: op welke grond er op deze dag een ondernemingsraad met de rechten van deze wet is, of `none`. Ontheffing van de Raad geldt
alleen voor de wettelijke plicht; een cao die ook een ondernemingsraad voorschrijft, blijft gelden. -/
@[artikel "2" 1, artikel "5" 1, artikel "5" 4, artikel "5a" 1, artikel "5a" 2]
def Onderneming.grond (o : Onderneming) (d : Dag) : Option Instellingsgrond :=
  if o.wettelijkVerplicht d then some .wet
  else if o.caoVerplicht then some .cao
  else if o.vrijwillig.any (·.meegedeeld.any (· ≤ d)) then some .vrijwillig
  else none

/-- **Een vrijwillige ondernemingsraad waarvan de bedrijfscommissie niets weet, heeft geen wettelijke rechten.** Hij kan dan bijvoorbeeld geen beroep doen
op zijn adviesrecht. -/
theorem vrijwillig_zonderMededeling (o : Onderneming) (d : Dag) (hp : o.personen < 50) (hc : o.caoVerplicht = false)
    (hv : o.vrijwillig.any (·.meegedeeld.isSome) = false) : o.grond d = none := by
  have h1 : o.wettelijkVerplicht d = false := by simp [Onderneming.wettelijkVerplicht, grensOndernemingsraad, Nat.not_le.2 hp]
  have h2 : o.vrijwillig.any (·.meegedeeld.any (· ≤ d)) = false := by
    rcases hx : o.vrijwillig with _ | ⟨_ | m⟩ <;> simp_all
  simp only [Onderneming.grond, h1, hc, h2]; rfl

/-- **Een verzoek om ontheffing werkt meteen als ontheffing**, tot het laatste rechtsmiddel is uitgeput. Een bedrijf met honderd mensen heeft zo lang geen
verplichte ondernemingsraad. -/
theorem verzoek_schortOp (n : Nat) (d : Dag) : (Onderneming.mk n false .verzoekLoopt none).grond d = none := by
  simp [Onderneming.grond, Onderneming.wettelijkVerplicht, Ontheffingsstand.vrijOp]

/-- **Vijftig is genoeg, negenenveertig niet.** -/
theorem grens_vijftig (n : Nat) (d : Dag) : (Onderneming.mk n false .geen none).grond d = some .wet ↔ 50 ≤ n := by
  by_cases h : 50 ≤ n <;> simp [Onderneming.grond, Onderneming.wettelijkVerplicht, Ontheffingsstand.vrijOp, grensOndernemingsraad, h]

/-- **Met uitzendkrachten kan een bedrijf lang onder de grens blijven.** Negenenveertig vaste mensen en daarnaast hoeveel uitzendkrachten ook die er nog geen vijftien
maanden werken: er is geen ondernemingsraad nodig. Komt er één vaste kracht bij, dan wel. -/
theorem uitzendkrachten_onderGrens (n m : Nat) (hm : m < 15) (d : Dag) :
    let vast : Werkende := ⟨.inDienst false, ⟨false, false⟩, [1], 1⟩
    let uitzend : Werkende := ⟨.uitzendkracht m, ⟨false, false⟩, [1], 1⟩
    (Onderneming.mk (werkzamePersonen (List.replicate 49 vast ++ List.replicate n uitzend) 1) false .geen none).grond d = none ∧
      (Onderneming.mk (werkzamePersonen (List.replicate 50 vast ++ List.replicate n uitzend) 1) false .geen none).grond d = some .wet := by
  intro vast uitzend
  have hv : vast.teltIn 1 = true := by decide
  have hu : uitzend.teltIn 1 = false := by
    have : ¬ 15 ≤ m := by omega
    simp [uitzend, Werkende.teltIn, Werkende.werkzaam, art1_lid3_uitzendmaanden, this]
  have h (k : Nat) : werkzamePersonen (List.replicate k vast ++ List.replicate n uitzend) 1 = k := by
    simp [werkzamePersonen, List.filter_append, hv, hu]
  rw [h, h]
  exact ⟨by simp [Onderneming.grond, Onderneming.wettelijkVerplicht, grensOndernemingsraad], (grens_vijftig 50 d).2 (by decide)⟩

/-! ## Het einde (art. 2 lid 2, 5a) -/

/-- Een bestaande ondernemingsraad waarvan de grond wegvalt. -/
@[artikel "2" 2, artikel "5a" 1, artikel "5a" 2]
structure Beeindiging where
  grond : Instellingsgrond
  /-- De laatste dag van de lopende zittingsperiode. -/
  eindeZittingsperiode : Dag
  /-- Art. 2 lid 2 en 5a lid 1: de ondernemer houdt de raad vrijwillig in stand. -/
  vrijwilligVoortgezet : Bool := false
  /-- Art. 5a lid 2: de ondernemer besluit de raad op te heffen. -/
  opheffingsbesluit : Bool := false
  /-- Art. 5a lid 2: "op grond van een belangrijke wijziging van de omstandigheden" (oordeel). -/
  belangrijkeWijziging : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2 lid 2 en 5a: de dag waarop de raad ophoudt te bestaan, of `none` als hij blijft. Bij een verplichte raad gaat dat vanzelf; een
vrijwillige raad moet worden opgeheven. -/
@[artikel "2" 2, artikel "5a" 1, artikel "5a" 2]
def Beeindiging.einde (b : Beeindiging) : Option Dag :=
  let eindigt := match b.grond with
    | .wet | .cao => !b.vrijwilligVoortgezet
    | .vrijwillig => b.opheffingsbesluit && b.belangrijkeWijziging
  if eindigt then some b.eindeZittingsperiode else none

/-- **Een zittende ondernemingsraad wordt nooit halverwege weggestuurd.** Ook als het personeel krimpt of de ondernemer spijt heeft, maakt hij zijn
zittingsperiode af. -/
theorem einde_nooitTussentijds (b : Beeindiging) (d : Dag) (h : b.einde = some d) : d = b.eindeZittingsperiode := by
  unfold Beeindiging.einde at h
  simp only at h
  split at h <;> simp_all

/-- Spijt is geen grond: zonder belangrijke wijziging van de omstandigheden blijft een vrijwillige raad bestaan. -/
theorem vrijwillig_geenSpijt (e : Dag) (v o : Bool) : (Beeindiging.mk .vrijwillig e v o false).einde = none := by cases o <;> rfl

/-! ## Gemeenschappelijk of apart (art. 3 en 4) -/

/-- Voor welk deel van zijn ondernemingen de ondernemer een raad instelt (art. 3 en 4). -/
@[artikel "3" 1, artikel "3" 2, artikel "4" 1]
inductive Raadsbereik where
  /-- Art. 3: twee of meer ondernemingen samen; de aantallen personen. `inGroep`: van verschillende ondernemers in een groep. -/
  | gemeenschappelijk (personen : List Nat) (inGroep : Bool)
  /-- Art. 4: een onderdeel van een onderneming; het aantal personen in de hele onderneming en in het onderdeel. -/
  | onderdeel (heel deel : Nat)
  deriving DecidableEq, Repr

/-- Art. 3 lid 1 en 2 en 4 lid 1: moet de ondernemer deze raad instellen? `bevorderlijk`: "bevorderlijk … voor een goede toepassing van deze wet"
(oordeel). `namensGroep`: de groep wees een ondernemer aan die namens allen optreedt (art. 3 lid 2). -/
@[artikel "3" 1, artikel "3" 2, artikel "4" 1]
def Raadsbereik.instellen (bevorderlijk namensGroep : Bool) : Raadsbereik → Bool
  | .gemeenschappelijk ps inGroep => bevorderlijk && decide (2 ≤ ps.length) && decide (grensOndernemingsraad ≤ ps.sum) && (!inGroep || namensGroep)
  | .onderdeel heel _ => bevorderlijk && decide (grensOndernemingsraad ≤ heel)

/-- Art. 3 lid 3 en 4 lid 2: het geheel of het onderdeel telt daarna als één onderneming, met dit aantal personen. -/
@[artikel "3" 3, artikel "4" 2]
def Raadsbereik.alsOnderneming : Raadsbereik → Onderneming
  | .gemeenschappelijk ps _ => { personen := ps.sum }
  | .onderdeel _ deel => { personen := deel }

/-- **Ook drie winkels van twintig mensen krijgen samen een ondernemingsraad**: samen zijn zij één onderneming met de gewone plicht van art. 2. -/
theorem gemeenschappelijk_verplicht (ps : List Nat) (g b n : Bool) (h : (Raadsbereik.gemeenschappelijk ps g).instellen b n = true) (d : Dag) :
    (Raadsbereik.gemeenschappelijk ps g).alsOnderneming.grond d = some .wet := by
  simp only [Raadsbereik.instellen, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (grens_vijftig _ d).2 h.1.2

/-- **Een onderdeel mag kleiner zijn dan vijftig.** Art. 4 kijkt naar de hele onderneming. Zo'n raad staat dan niet op art. 2 maar op art. 4 zelf. -/
theorem onderdeel_magKlein (d : Dag) : (Raadsbereik.onderdeel 60 20).instellen true false = true ∧
    (Raadsbereik.onderdeel 60 20).alsOnderneming.grond d = none := by
  refine ⟨by decide, ?_⟩
  simp [Raadsbereik.alsOnderneming, Onderneming.grond, Onderneming.wettelijkVerplicht, grensOndernemingsraad]

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- Over de werkgelegenheid moet de ondernemer praten, maar niet tot een akkoord proberen te komen; dat hoeft alleen bij ingrijpende beslissingen. -/
theorem raadpleging_zonderAkkoord (o : Raadplegingsonderwerp) : (Raadplegingsvoorziening.mk true true true true false).voldoet o = true ↔ o ≠ .ingrijpendeBeslissingen := by
  cases o <;> decide

/-- Bij een echte raadpleging zijn alle vier de eerste eisen nodig. -/
theorem raadpleging_elkeEis (i p b s a : Bool) : (Raadplegingsvoorziening.mk i p b s a).voldoet .ingrijpendeBeslissingen = true ↔ i = true ∧ p = true ∧ b = true ∧ s = true ∧ a = true := by
  cases i <;> cases p <;> cases b <;> cases s <;> cases a <;> decide

/-- Een ontheffing vraagt een schriftelijk besluit op verzoek, bijzondere omstandigheden en het horen van de vakbonden, en duurt hoogstens vijf jaar. -/
theorem ontheffing_elkeEis (v s b g : Bool) (j : Nat) (d : Dag) :
    (Ontheffing.mk v s b (fun _ => ⟨true, true, true, true, true⟩) g d j).verleenbaar = true ↔ v = true ∧ s = true ∧ b = true ∧ g = true ∧ j ≤ 5 := by
  have h : ([Raadplegingsonderwerp.activiteiten, .werkgelegenheid, .ingrijpendeBeslissingen].all fun x => (Raadplegingsvoorziening.mk true true true true true).voldoet x) = true := by decide
  have hj : decide (j ≤ art5_lid1_maximumJaren) = true ↔ j ≤ 5 := decide_eq_true_iff
  simp only [Ontheffing.verleenbaar, h, Bool.and_true, Bool.and_eq_true, hj, and_assoc]

/-- Een verleende ontheffing werkt van haar eerste dag tot de dag waarop de termijn voorbij is: hier 1 mei 2024 tot 1 mei 2026. -/
theorem ontheffing_looptijd : let o := Ontheffingsstand.verleend ⟨true, true, true, fun _ => ⟨true, true, true, true, true⟩, true, Datum.nr ⟨2024, 5, 1⟩, 2⟩
    [Datum.nr ⟨2024, 4, 30⟩, Datum.nr ⟨2024, 5, 1⟩, Datum.nr ⟨2026, 4, 30⟩, Datum.nr ⟨2026, 5, 1⟩].map o.vrijOp = [false, true, true, false] := by decide +kernel

/-- Samen instellen vraagt twee ondernemingen, samen vijftig personen, een goede reden, en in een groep iemand die namens allen optreedt. -/
theorem gemeenschappelijk_elkeEis (b n : Bool) : (Raadsbereik.gemeenschappelijk [25, 25] true).instellen b n = (b && n) ∧ (Raadsbereik.gemeenschappelijk [25, 24] false).instellen b n = false ∧
    (Raadsbereik.gemeenschappelijk [60] false).instellen b n = false ∧ (Raadsbereik.onderdeel 49 20).instellen b n = false := by cases b <;> cases n <;> decide

/-- Een vrijwillige raad verdwijnt pas na een opheffingsbesluit wegens een belangrijke wijziging; een verplichte raad vanzelf, tenzij de ondernemer hem houdt. -/
theorem einde_perGrond (e : Dag) (v o w : Bool) : (Beeindiging.mk .vrijwillig e v o w).einde = (if o && w then some e else none) ∧
    (Beeindiging.mk .wet e v o w).einde = (if v then none else some e) ∧ (Beeindiging.mk .cao e v o w).einde = (if v then none else some e) := by
  cases v <;> cases o <;> cases w <;> exact ⟨rfl, rfl, rfl⟩

end Wetgeving.WetOpDeOndernemingsraden
