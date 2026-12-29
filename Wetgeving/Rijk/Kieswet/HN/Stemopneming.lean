import Wetgeving.Rijk.Kieswet.HP.Kandidaten

/-!
# Kieswet, hoofdstuk N, Na, O en P § 1: het tellen van de stemmen

Bron: BWBR0004627, toestand 1 oktober 2026 (zie `HA/Begrippen.lean`). Of een kiezer zijn keuze "op ondubbelzinnige wijze"
kenbaar maakte, en of een bijvoeging hem herkenbaar maakt, is een oordeel van het bureau (art. N 8) en dus invoer.
Transport, verzegeling en processen-verbaal zijn niet uitgewerkt.
-/

namespace Wetgeving.Kieswet

/-! ## Art. N 7, N 26 en T 8: geldig, blanco of ongeldig -/

/-- Hoe een stem telt. -/
@[artikel "N 7", artikel "N 26", artikel "T 8"]
inductive Stem where
  /-- Geldig, op deze lijst en dit nummer. -/
  | geldig (lijst nummer : Nat)
  | blanco
  | ongeldig
  deriving DecidableEq, Repr

/-- Een stembiljet uit de stembus in het stemlokaal. -/
structure Stembiljet where
  /-- Art. N 7 lid 2: het biljet dat de wet voorschrijft. -/
  voorgeschreven : Bool := true
  /-- Er is geheel of gedeeltelijk een wit stipje rood gemaakt. -/
  roodGemaakt : Bool := true
  /-- Er is anderszins op geschreven of getekend. -/
  andersBeschreven : Bool := false
  /-- De kandidaat voor wie ondubbelzinnig is gekozen door rood maken: lijst en nummer. -/
  keuze : Option (Nat × Nat)
  /-- Er staat iets bij waardoor de kiezer kan worden geïdentificeerd. -/
  herkenbaar : Bool := false
  deriving DecidableEq, Repr

/-- Art. N 7 en T 8: eerst de vraag of het biljet het juiste is, dan blanco, dan de rest. -/
@[artikel "N 7", artikel "N 8" 1, artikel "T 8"]
def art_N7_stem (b : Stembiljet) : Stem :=
  if !b.voorgeschreven then .ongeldig
  else if !b.roodGemaakt && !b.andersBeschreven then .blanco
  else if b.herkenbaar then .ongeldig
  else if !b.roodGemaakt then .ongeldig
  else match b.keuze with
    | some (l, k) => .geldig l k
    | none => .ongeldig

/-- Wie niets rood maakt maar wel iets opschrijft, stemt ongeldig, niet blanco. -/
theorem art_N7_beschrevenZonderKeuze (b : Stembiljet) (h1 : b.voorgeschreven = true) (h2 : b.roodGemaakt = false)
    (h3 : b.andersBeschreven = true) : art_N7_stem b = .ongeldig := by
  simp [art_N7_stem, h1, h2, h3]

/-- Een briefstembiljet: vakjes voor de lijst en voor het nummer van de kandidaat (art. M 7 lid 1). -/
@[artikel "M 7" 1]
structure Briefstembiljet where
  voorgeschreven : Bool := true
  /-- De lijst waarvan het vakje ondubbelzinnig is ingekleurd. -/
  lijst : Option Nat
  /-- Het nummer waarvan het vakje ondubbelzinnig is ingekleurd. -/
  nummer : Option Nat
  /-- Er is geen enkel vakje ingekleurd. -/
  geenVakje : Bool := false
  /-- Art. N 26 lid 4 onder b: bijschrijvingen wijzen op een andere kandidaat dan de eerste. -/
  bijschrijvingAndereKandidaat : Bool := false
  herkenbaar : Bool := false
  deriving DecidableEq, Repr

/-- Art. N 26 lid 2–5: een briefstem. Wie alleen een lijst inkleurt, stemt op de eerste kandidaat van die lijst (lid 4). De
onderdelen a en b van lid 4 staan er zonder "en" of "of" tussen; ze gelden hier allebei (zie de README).

Anders dan in het stemlokaal is een biljet met een niet-herkenbare opmerking maar zonder ingekleurd vakje hier blanco. -/
@[artikel "N 26"]
def art_N26_stem (b : Briefstembiljet) : Stem :=
  if !b.voorgeschreven || b.herkenbaar then .ongeldig
  else if b.geenVakje then .blanco
  else match b.lijst, b.nummer with
    | some l, some k => .geldig l k
    | some l, none => if b.bijschrijvingAndereKandidaat then .ongeldig else .geldig l 1
    | none, _ => .ongeldig

/-- Dezelfde kiezer, dezelfde opmerking op een verder leeg biljet: ongeldig in het stemlokaal, blanco per brief. -/
theorem art_N7_N26_verschil :
    art_N7_stem { roodGemaakt := false, andersBeschreven := true, keuze := none } = .ongeldig ∧
    art_N26_stem { lijst := none, nummer := none, geenVakje := true } = .blanco := by decide

/-! ## Art. N 6, N 8a, N 25 en Na 18: de aantallen -/

/-- De telling van een bureau. -/
@[artikel "N 6", artikel "Na 18", artikel "O 16"]
structure Telling where
  /-- Per lijst het aantal stemmen per kandidaat. -/
  perKandidaat : List (List Nat)
  blanco : Nat
  ongeldig : Nat
  /-- Art. N 1a: geldige stempassen, kiezerspassen en volmachtbewijzen; per brief: briefstembewijzen (art. N 21). -/
  stempassen : Nat := 0
  kiezerspassen : Nat := 0
  volmachten : Nat := 0
  briefstembewijzen : Nat := 0
  deriving DecidableEq, Repr

/-- Art. N 6 lid 1 onder b: de stemcijfers per lijst. -/
@[artikel "N 6" 1, artikel "Na 18" 1]
def Telling.perLijst (t : Telling) : List Nat := t.perKandidaat.map List.sum

/-- Art. N 6 lid 3 en Na 18 lid 3: het aantal getelde stemmen. -/
@[artikel "N 6" 3, artikel "Na 18" 3]
def Telling.geteld (t : Telling) : Nat := t.perLijst.sum + t.blanco + t.ongeldig

/-- Art. N 1a lid 1, N 21 lid 1 en P 20 lid 1 onder g: het aantal toegelaten kiezers. -/
@[artikel "N 1a" 1, artikel "N 21" 1, artikel "P 20" 1]
def Telling.toegelaten (t : Telling) : Nat := t.stempassen + t.kiezerspassen + t.volmachten + t.briefstembewijzen

/-- Art. N 8a lid 1 en N 27 lid 1: het telverschil (positief: meer stemmen dan kiezers). -/
@[artikel "N 8a" 1, artikel "N 27" 1]
def Telling.verschil (t : Telling) : Int := t.geteld - t.toegelaten

/-- Tel twee tellingen op, zoals het gemeentelijk stembureau, het hoofdstembureau en het centraal stembureau doen. -/
def Telling.plus (s t : Telling) : Telling where
  perKandidaat := List.zipWith (List.zipWith (· + ·)) s.perKandidaat t.perKandidaat
  blanco := s.blanco + t.blanco
  ongeldig := s.ongeldig + t.ongeldig
  stempassen := s.stempassen + t.stempassen
  kiezerspassen := s.kiezerspassen + t.kiezerspassen
  volmachten := s.volmachten + t.volmachten
  briefstembewijzen := s.briefstembewijzen + t.briefstembewijzen

private theorem zipWith_som (a b : List Nat) (h : a.length = b.length) :
    (List.zipWith (· + ·) a b).sum = a.sum + b.sum := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x r ih =>
    cases b with
    | nil => simp at h
    | cons y s => simp at h ⊢; have := ih s h; omega

private theorem perLijst_som (a b : List (List Nat)) (h : a.map List.length = b.map List.length) :
    ((List.zipWith (List.zipWith (· + ·)) a b).map List.sum).sum = (a.map List.sum).sum + (b.map List.sum).sum := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x r ih =>
    cases b with
    | nil => simp at h
    | cons y s =>
      simp only [List.map_cons, List.cons.injEq] at h
      have h1 := zipWith_som x y h.1
      have h2 := ih s h.2
      simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, h1, h2]; omega

/-- Bij optellen over stembureaus gaat geen stem verloren, als de lijsten gelijk zijn. -/
theorem Telling.plus_geteld (s t : Telling)
    (h : s.perKandidaat.map List.length = t.perKandidaat.map List.length) :
    (s.plus t).geteld = s.geteld + t.geteld := by
  have := perLijst_som s.perKandidaat t.perKandidaat h
  simp only [Telling.geteld, Telling.perLijst, Telling.plus] at *
  omega

/-! ## Wanneer opnieuw wordt geteld -/

/-- Art. Na 12, Na 20 en O 15: het gemeentelijk stembureau (voor een stembureau) en het nationaal briefstembureau (voor een
briefstembureau) laten opnieuw tellen bij een verschil zonder verklaring, een vermoeden van een fout, of een vastgestelde
fout. -/
@[artikel "Na 12", artikel "Na 20" 1, artikel "O 15" 1]
def art_Na12_opnieuwTellen (t : Telling) (volledigVerklaard vermoedenFout fout : Bool) : Bool :=
  (t.verschil != 0 && !volledigVerklaard) || vermoedenFout || fout

/-- Een telling die klopt, of waarvan het verschil volledig is verklaard, hoeft zonder vermoeden van een fout niet over. -/
theorem art_Na12_nietNodig (t : Telling) (v : Bool) (h : t.verschil = 0 ∨ v = true) :
    art_Na12_opnieuwTellen t v false false = false := by
  rcases h with h | h <;> simp [art_Na12_opnieuwTellen, h]

/-- Art. Na 14: na een nieuwe telling gelden de aantallen van het corrigendum. -/
@[artikel "Na 14" 2]
def art_Na14_geldend (oorspronkelijk : Telling) (corrigendum : Option Telling) : Telling :=
  corrigendum.getD oorspronkelijk

/-- Art. P 21 lid 1: het centraal stembureau kan voor de bekendmaking opnieuw laten tellen als er een ernstig vermoeden is van
fouten die de zetelverdeling kunnen raken. Voor de Eerste Kamer stelt art. U 17 die eis niet. -/
@[artikel "P 21" 1, artikel "U 17"]
def art_P21_bevoegd (orgaan : Vertegenwoordiging) (ernstigVermoeden kanZetelverdelingRaken uitslagBekend : Bool) : Bool :=
  orgaan == .eersteKamer || (ernstigVermoeden && kanZetelverdelingRaken && !uitslagBekend)

/-- Kan een fout van ten hoogste `marge` stemmen op één lijst de zetelverdeling raken? Dit rekent met de zetelverdeling van de wet:
haal bij lijst `i` ten hoogste `marge` stemmen weg of tel ze erbij, en vergelijk. Alleen een hulpmiddel bij het oordeel van art. P 21. -/
@[artikel "P 21" 1]
def zetelsGevoelig (orgaan : Vertegenwoordiging) (n : Nat) (ls : List Lijst) (i marge : Nat) : Bool :=
  let met := fun (f : Nat → Nat) => ls.modify i fun l => { l with stemcijfer := f l.stemcijfer }
  (List.range (marge + 1)).any fun d =>
    zetelverdeling orgaan n (met (· + d)) != zetelverdeling orgaan n ls ||
      zetelverdeling orgaan n (met (· - d)) != zetelverdeling orgaan n ls

/-- Art. N 1: het besluit om centraal te tellen is uiterlijk op de dag van de kandidaatstelling bekend. -/
@[artikel "N 1"]
def art_N1_centraalTellen (besluitBekend kandidaatstelling : Dag) : Bool := decide (besluitBekend ≤ kandidaatstelling)

/-- Art. Y 22b met Na 29 en O 19: bij het Europees Parlement deelt het bureau zijn uitkomst pas mee als overal in de Unie de stembussen dicht
zijn. Tellen mag eerder. -/
@[artikel "Y 22b", artikel "Na 29"]
def art_Y22b_magMeedelen (orgaan : Vertegenwoordiging) (laatsteStembusGesloten : Bool) : Bool :=
  orgaan != .europeesParlement || laatsteStembusGesloten

/-- Alleen de uitslag van het Europees Parlement moet op een ander land wachten. -/
theorem art_Y22b_alleenEuropa (o : Vertegenwoordiging) : art_Y22b_magMeedelen o false = false ↔ o = .europeesParlement := by
  cases o <;> decide

-- Twee stemmen meer dan kiezers: opnieuw tellen, tenzij verklaard.
example : art_Na12_opnieuwTellen { perKandidaat := [[60, 20], [18, 1]], blanco := 2, ongeldig := 1, stempassen := 100 }
    false false false = true := by decide

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- **Een briefstem op alleen een lijst gaat naar de eerste kandidaat**, tenzij de kiezer er een andere bij schreef. Een verkeerd of herkenbaar biljet is altijd ongeldig, ook als het
verder leeg of juist is ingevuld. -/
theorem art_N26_gevallen (l k : Nat) (g b : Bool) (n : Option Nat) : art_N26_stem ⟨true, some l, none, false, b, false⟩ = (if b then .ongeldig else .geldig l 1) ∧
    art_N26_stem ⟨true, some l, some k, false, b, false⟩ = .geldig l k ∧ art_N26_stem ⟨true, none, some k, false, b, false⟩ = .ongeldig ∧
    art_N26_stem ⟨false, some l, n, g, b, false⟩ = .ongeldig ∧ art_N26_stem ⟨true, some l, n, g, b, true⟩ = .ongeldig := by cases b <;> cases g <;> cases n <;> simp [art_N26_stem]

/-- In het stemlokaal is een leeg biljet blanco en een goed ingevuld biljet geldig; één herkenbaar teken maakt het tweede ongeldig. -/
theorem art_N7_gevallen (l k : Nat) (a : Bool) : art_N7_stem { roodGemaakt := false, keuze := none } = .blanco ∧ art_N7_stem { andersBeschreven := a, keuze := some (l, k) } = .geldig l k ∧
    art_N7_stem { andersBeschreven := a, keuze := some (l, k), herkenbaar := true } = .ongeldig ∧ art_N7_stem { keuze := none } = .ongeldig := by cases a <;> simp [art_N7_stem]

/-- **Opnieuw tellen vraagt een ernstig vermoeden dat ook een zetel kan schelen, en kan niet meer na de uitslag.** Voor de Eerste Kamer is dat allemaal niet nodig. -/
theorem art_P21_elkeEis (e z u : Bool) : (art_P21_bevoegd .tweedeKamer e z u = true ↔ e = true ∧ z = true ∧ u = false) ∧ art_P21_bevoegd .eersteKamer e z u = true := by
  cases e <;> cases z <;> cases u <;> decide

/-- **Bij 51 tegen 49 stemmen om één zetel telt een fout van drie, niet van twee.** Met twee stemmen minder staat het gelijk en beslist het lot, hier voor de eerste lijst. -/
theorem zetelsGevoelig_drie : zetelsGevoelig .gemeenteraad 1 [⟨51, 9⟩, ⟨49, 9⟩] 0 2 = false ∧ zetelsGevoelig .gemeenteraad 1 [⟨51, 9⟩, ⟨49, 9⟩] 0 3 = true := by decide

/-- Centraal tellen kan nog op de dag van de kandidaatstelling worden bekendgemaakt, en een dag later niet meer. -/
theorem art_N1_uiterlijk (k : Nat) : art_N1_centraalTellen k k = true ∧ art_N1_centraalTellen (k + 1) k = false := by simp [art_N1_centraalTellen]

/-- Een vermoeden van een fout is genoeg om opnieuw te tellen, en een vastgestelde fout ook, zelfs als alle aantallen kloppen. -/
theorem art_Na12_elkApart (t : Telling) (v f : Bool) : art_Na12_opnieuwTellen t v true f = true ∧ art_Na12_opnieuwTellen t v f true = true := by simp [art_Na12_opnieuwTellen]

end Wetgeving.Kieswet
