import Wetgeving.Rijk.WetOpDeOndernemingsraden.H04.Overleg
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H04a.Advies
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H05a.KleineOndernemingen

/-!
# Wet op de ondernemingsraden, hoofdstuk VI (art. 36 en 36a): naar de kantonrechter

Bron: BWBR0002747, toestand van 18 februari 2023.
<https://wetten.overheid.nl/BWBR0002747/2023-02-18>
-/

namespace Wetgeving.WetOpDeOndernemingsraden

/-- Wie naar de kantonrechter gaat (art. 36 lid 1 en 2, 36a). -/
@[artikel "36" 1, artikel "36" 2, artikel "36a"]
inductive Verzoeker where
  | ondernemer
  | ondernemingsraad
  /-- Een andere belanghebbende, zoals een personeelslid of een vakbond. -/
  | anderBelanghebbende
  | buitenstaander
  deriving DecidableEq, Repr

/-- Wat de wederpartij volgens de verzoeker niet naleeft (art. 36 lid 1 en 2). -/
@[artikel "36" 1, artikel "36" 2]
inductive Nalevingsonderwerp where
  | instellenOfInStandHouden
  /-- Het voorlopige of definitieve reglement. -/
  | reglement
  | verkiezing
  /-- Bekendmaken van agenda's en verslagen. -/
  | agendaEnVerslagen
  /-- Al het andere in de wet, zoals art. 25 of 31. -/
  | overig
  deriving DecidableEq, Repr

/-- Art. 36 lid 1 en 2: mag deze verzoeker hierover naar de kantonrechter? -/
@[artikel "36" 1, artikel "36" 2]
def Verzoeker.mag (o : Nalevingsonderwerp) : Verzoeker → Bool
  | .ondernemer | .ondernemingsraad => true
  | .anderBelanghebbende => o != .overig
  | .buitenstaander => false

/-- **Een werknemer kan een ondernemingsraad afdwingen, maar niet een adviesaanvraag.** Of de ondernemer advies vraagt, kan alleen de raad zelf aan de rechter
voorleggen. -/
theorem werknemer_afdwingen (o : Nalevingsonderwerp) : Verzoeker.anderBelanghebbende.mag o = true ↔ o ≠ .overig := by cases o <;> decide

/-- Waarover het verzoek aan de kantonrechter gaat, voor zover art. 36 lid 3 en 4 het onderscheiden. -/
@[artikel "36" 3, artikel "36" 4]
inductive Kantonverzoek where
  /-- Lid 3: naleving van art. 25 bij een besluit. `beroepOndernemingskamer`: de raad ging, eerder of later, tegen dat besluit in beroep (art. 26). -/
  | naleving25 (beroepOndernemingskamer : Bool)
  /-- Lid 4: vervangende toestemming (art. 27 lid 4). `eisArbo`: over hetzelfde is een eis gesteld op grond van de Arbeidsomstandighedenwet. -/
  | toestemming27 (eisArbo : Bool)
  /-- Lid 4: het verzoek na een beroep op nietigheid (art. 27 lid 6). -/
  | nietigheid27 (eisArbo : Bool)
  | ander
  deriving DecidableEq, Repr

vereist Arbeidsomstandighedenwet art "27" voor Kantonverzoek omdat "art. 36 lid 4: een eis tot naleving"

/-- Art. 36 lid 3 en 4: is het verzoek ontvankelijk? -/
@[artikel "36" 3, artikel "36" 4]
def Kantonverzoek.ontvankelijk : Kantonverzoek → Bool
  | .naleving25 beroep => !beroep
  | .toestemming27 eis | .nietigheid27 eis => !eis
  | .ander => true

/-- **De raad moet kiezen**: over hetzelfde besluit gaat hij naar de kantonrechter of naar de ondernemingskamer, niet naar allebei. Een beroep dat pas later
komt, laat het eerste verzoek alsnog stranden. -/
theorem eenRechter (b : BesluitNaAdvies) (n beroepIngesteld : Bool) (d : Dag) (h : beroepIngesteld = art26_beroepOpen b n d) :
    (Kantonverzoek.naleving25 beroepIngesteld).ontvankelijk = !art26_beroepOpen b n d := by rw [h]; rfl

/-- Wat de kantonrechter kan opleggen (art. 36 lid 5). -/
@[artikel "36" 5]
inductive Gevolg where
  /-- De verplichting om iets te doen of te laten. -/
  | verplichting
  /-- De raad ontbinden, met de plicht een nieuwe te laten kiezen. -/
  | ontbinding
  /-- De ondernemer machtigen zelf een nieuwe raad te laten kiezen. -/
  | machtigingOndernemer
  deriving DecidableEq, Repr

/-- Hoever het met de naleving is. -/
@[artikel "36" 5]
structure Nakoming where
  jegens : Overlegpartij
  /-- Een opgelegde verplichting is niet nagekomen. -/
  verplichtingGenegeerd : Bool := false
  /-- De raad is ontbonden en laat geen nieuwe kiezen. -/
  geenNieuweRaad : Bool := false
  deriving DecidableEq, Repr

/-- Art. 36 lid 5: wat nu mogelijk is. -/
@[artikel "36" 5]
def Nakoming.mogelijk (n : Nakoming) : Gevolg → Bool
  | .verplichting => true
  | .ontbinding => n.jegens == .ondernemingsraad && n.verplichtingGenegeerd
  | .machtigingOndernemer => n.jegens == .ondernemingsraad && n.verplichtingGenegeerd && n.geenNieuweRaad

/-- Art. 26 lid 6 en 36 lid 5: het is verboden een opgelegde verplichting niet na te komen. In art. 36 lid 5 geldt dat verbod alleen voor de ondernemer. Dat verbod is
een economisch delict, zie `Samenhang/EconomischeDelicten.lean`. -/
@[artikel "26" 6, artikel "36" 5]
def Nakoming.verboden (n : Nakoming) : Bool := n.jegens == .ondernemer && n.verplichtingGenegeerd

/-- **De ondernemer pleegt een strafbaar feit, de raad verliest zijn zetels.** Wie een uitspraak negeert, krijgt een ander gevolg al naargelang de partij. -/
theorem negeren_gevolg (p : Overlegpartij) : (Nakoming.mk p true false).verboden = !(Nakoming.mk p true false).mogelijk .ontbinding := by cases p <;> rfl

/-- Een ontbinding komt nooit als eerste: er is eerst een genegeerde verplichting. -/
theorem ontbinding_laatste (n : Nakoming) (h : n.verplichtingGenegeerd = false) (g : Gevolg) (hg : n.mogelijk g = true) : g = .verplichting := by
  cases g <;> simp_all [Nakoming.mogelijk]

/-- Wie naleving van art. 35b vraagt (art. 36a). -/
@[artikel "36a"]
inductive Verzoeker36a where
  | personeelslid (p : Personeelslid)
  | vereniging (v : Werknemersvereniging)
  deriving Repr

/-- Art. 36a: een personeelslid dat minstens zes maanden meetelt, of een erkende vakbond met minstens één lid in de onderneming. -/
@[artikel "36a"]
def Verzoeker36a.mag (v : Verzoeker36a) (op : Dag) : Bool :=
  match v with
  | .personeelslid p => art35b_lid8_geldtVoor p
  | .vereniging v => v.erkend op && v.leden.any (·.werkende.werkzaam)

/-- **Een vakbond die in een onderneming een kandidatenlijst mag indienen, mag er ook naleving van art. 35b eisen.** Andersom niet: voor de lijst moet een lid
al drie maanden in dienst zijn en is overleg nodig. -/
theorem lijstrecht_vorderingsrecht (v : Werknemersvereniging) (o : Bool) (op : Dag) (e : Diensttijdeis) (h : (Lijstindiener.vereniging v o).toegestaan op e = true) :
    (Verzoeker36a.vereniging v).mag op = true := by
  simp only [Lijstindiener.toegestaan, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨⟨h1, p, hp, hk⟩, _⟩ := h
  simp only [Verzoeker36a.mag, Bool.and_eq_true, List.any_eq_true]
  simp only [Personeelslid.kiesgerechtigd, Bool.and_eq_true] at hk
  exact ⟨h1, p, hp, hk.1⟩

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- Een buitenstaander komt er niet in, en over de overige plichten alleen raad en ondernemer. -/
theorem verzoeker_wie (v : Verzoeker) : (v.mag .overig = true ↔ v = .ondernemer ∨ v = .ondernemingsraad) ∧ (v.mag .verkiezing = false ↔ v = .buitenstaander) := by cases v <;> decide

/-- De ondernemer mag pas zelf een raad laten kiezen als de ontbonden raad dat ook nalaat. -/
theorem machtiging_elkeEis (g n : Bool) : (Nakoming.mk .ondernemingsraad g n).mogelijk .machtigingOndernemer = (g && n) ∧ (Nakoming.mk .ondernemer g n).mogelijk .machtigingOndernemer = false := by
  cases g <;> cases n <;> decide

end Wetgeving.WetOpDeOndernemingsraden
