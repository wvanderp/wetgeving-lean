import Basis.VerkeerdeVerwijzing
/-!
# Hoofdstuk 3 — Opbouw van de artikelen en controle van kruisverwijzingen

Brontekst: `bron/tekst/H3.md` (en `H1.md` voor de verwijzingen in 3:1).

We leggen de **opbouw** van elk artikel uit hoofdstuk 3 vast (hoeveel leden, hoeveel onderdelen
per lid, hoeveel subonderdelen 1°, 2°, … per onderdeel) en zetten **elke verwijzing** die in de
tekst van hoofdstuk 3 staat in een lijst. Daarna rekent Lean uit welke verwijzingen naar iets
wijzen dat niet bestaat.

Uitkomst (`art3_verwijzingen_kapot`): precies één verwijzing is kapot, namelijk
**3:8a lid 1 → "artikel 3:9, tweede lid onder … j"**: 3:9 lid 2 loopt maar tot en met onder i.

Niet in de lijst, omdat het geen nummer is: 3:2 ("bezoeker") verwijst naar "artikel
Toezichthouders". Dat is een niet ingevulde verwijzing; bedoeld is vermoedelijk 6:2
(Toezichthouders). Zie BEVINDINGEN_H3.md.

Of een verwijzing ook *inhoudelijk* klopt (zegt het doel wat de verwijzende tekst veronderstelt?),
kan deze tabel niet zien. Dat controleren we in de andere bestanden, door de verwijzing te
formaliseren met de begrippen van het doelartikel (bijvoorbeeld 3:13 → 3:8 lid 1 onder e en i in
`Uitoefening.lean`).
-/

namespace Wetgeving.APVNissewaard2020.H3

/-- Een artikelnummer `h:n` met een optionele letter (`s = 0`: geen letter, `1`: a, `2`: b, …).
Voorbeeld: 3:8a is `⟨3, 8, 1⟩`. -/
structure ArtNr where
  h : Nat
  n : Nat
  s : Nat := 0
  deriving DecidableEq, Repr

/-- Opbouw van een artikel: per lid een lijst met, per onderdeel (a, b, …), het aantal
subonderdelen (1°, 2°, …). Een artikel zonder genummerde leden heeft precies één lid. -/
abbrev Opbouw := List (List Nat)

/-- Kort: een lid met `k` onderdelen zonder subonderdelen. -/
def ond (k : Nat) : List Nat := List.replicate k 0

/-- De opbouw van de artikelen van hoofdstuk 3, zoals ze in `bron/tekst/H3.md` staan, plus de
artikelen uit hoofdstuk 1 waarnaar 3:1 verwijst. `none`: het artikel bestaat niet (of hoort
niet bij de tabel). 3:16 is "[gereserveerd]" en heeft geen leden. -/
def opbouw : ArtNr → Option Opbouw
  -- Hoofdstuk 1 (alleen wat 3:1 noemt; 1:3 is vervallen)
  | ⟨1, 2, 0⟩ => some [ond 0, ond 0, ond 0]
  | ⟨1, 4, 0⟩ => some [ond 0, ond 0, ond 0]
  | ⟨1, 5, 0⟩ => some [ond 0, ond 0]
  | ⟨1, 6, 0⟩ => some [ond 5, ond 0]
  | ⟨1, 7, 0⟩ => some [ond 0, ond 0]
  | ⟨1, 8, 0⟩ => some [ond 4, ond 0]
  -- Hoofdstuk 3
  | ⟨3, 1, 0⟩ => some [ond 0]
  | ⟨3, 2, 0⟩ => some [ond 0]            -- definities met streepjes, niet met letters
  | ⟨3, 2, 1⟩ => some [ond 0]            -- 3:2a
  | ⟨3, 3, 0⟩ => some (List.replicate 8 (ond 0))
  | ⟨3, 4, 0⟩ => some [ond 0]
  | ⟨3, 5, 0⟩ => some [ond 0, ond 0, ond 0]
  | ⟨3, 6, 0⟩ => some [ond 0, ond 12, ond 0, ond 0]
  | ⟨3, 7, 0⟩ => some [ond 11, ond 2, ond 0, ond 0, ond 6]
  | ⟨3, 8, 0⟩ => some [ond 9, ond 0]
  | ⟨3, 8, 1⟩ => some (List.replicate 6 (ond 0))   -- 3:8a
  | ⟨3, 9, 0⟩ => some [ond 7, ond 9]
  | ⟨3, 10, 0⟩ => some [ond 0]
  | ⟨3, 11, 0⟩ => some [ond 0, ond 0]
  | ⟨3, 12, 0⟩ => some [ond 0, ond 0, ond 0]
  | ⟨3, 13, 0⟩ => some [ond 3]
  | ⟨3, 14, 0⟩ => some [ond 2, ond 0]
  | ⟨3, 15, 0⟩ => some [ond 4, ond 15, ond 0, ond 0, ond 0, ond 0]
  | ⟨3, 16, 0⟩ => some []
  | ⟨3, 17, 0⟩ => some [ond 0, [0, 4, 0, 0, 0, 0, 0]]
  | ⟨3, 18, 0⟩ => some [ond 2]
  | ⟨3, 19, 0⟩ => some [ond 0]
  | ⟨3, 20, 0⟩ => some [ond 0]
  | ⟨3, 21, 0⟩ => some [ond 0, ond 0, ond 0]
  | ⟨3, 22, 0⟩ => some [ond 0, ond 0]
  | _ => none

/-- Een plek in de tekst: artikel, eventueel lid (vanaf 1), onderdeel (1 = a) en
subonderdeel (1 = 1°). -/
structure Plek where
  art : ArtNr
  lid : Option Nat := none
  ond : Option Nat := none
  sub : Option Nat := none
  deriving DecidableEq, Repr

/-- Bestaat onderdeel `o` (en subonderdeel `s`) in een lid met deze onderdelen? -/
def ondBestaat (onds : List Nat) (o s : Option Nat) : Bool :=
  match o with
  | none => s.isNone
  | some k =>
    1 ≤ k && k ≤ onds.length &&
      match s with
      | none => true
      | some j => 1 ≤ j && j ≤ onds.getD (k - 1) 0

/-- Bestaat de plek? Zonder lid mag een onderdeel alleen genoemd worden als het artikel één lid
heeft (zoals "artikel 3:13, aanhef en onder a"). -/
def Plek.bestaat (p : Plek) : Bool :=
  match opbouw p.art with
  | none => false
  | some leden =>
    match p.lid with
    | none =>
      match p.ond with
      | none => p.sub.isNone
      | some _ => leden.length == 1 && ondBestaat (leden.getD 0 []) p.ond p.sub
    | some l =>
      1 ≤ l && l ≤ leden.length && ondBestaat (leden.getD (l - 1) []) p.ond p.sub

/-- Een verwijzing in de tekst: van welke plek, naar welke plek. -/
structure Verwijzing where
  van : Plek
  naar : Plek
  deriving DecidableEq, Repr

/-- Hulpje: plek in hoofdstuk 3. -/
def p3 (n : Nat) (s : Nat := 0) (lid ond sub : Option Nat := none) : Plek :=
  ⟨⟨3, n, s⟩, lid, ond, sub⟩

/-- Alle genummerde verwijzingen in hoofdstuk 3, één per genoemd onderdeel. Een bereik als
"onder a tot en met f" staat er als losse verwijzingen in. -/
def art3_verwijzingen : List Verwijzing :=
  -- 3:1: "De artikelen 1:2 en 1:5 tot en met 1:8"
  [2, 5, 6, 7, 8].map (fun n => ⟨p3 1, ⟨⟨1, n, 0⟩, none, none, none⟩⟩) ++
  -- 3:6 lid 3: "het tweede lid, onder a, b, c, g en h"
  [1, 2, 3, 7, 8].map (fun o => ⟨p3 6 (lid := some 3), p3 6 (lid := some 2) (ond := some o)⟩) ++
  [ ⟨p3 7 (lid := some 1) (ond := some 10), p3 5⟩                               -- 3:7 l1 j
  , ⟨p3 7 (lid := some 2), p3 7 (lid := some 1) (ond := some 8)⟩ ] ++           -- 3:7 l2 → h
  -- 3:7 lid 3 en 4: "het eerste lid, onder h en i"
  ([3, 4].flatMap fun l => [8, 9].map fun o =>
      ⟨p3 7 (lid := some l), p3 7 (lid := some 1) (ond := some o)⟩) ++
  -- 3:7 lid 5 a: "artikel 3:9, eerste lid, aanhef en onder a tot en met f, of tweede lid,
  -- aanhef onder a tot en met g"
  (List.range 6).map (fun i => ⟨p3 7 (lid := some 5) (ond := some 1),
      p3 9 (lid := some 1) (ond := some (i + 1))⟩) ++
  (List.range 7).map (fun i => ⟨p3 7 (lid := some 5) (ond := some 1),
      p3 9 (lid := some 2) (ond := some (i + 1))⟩) ++
  [ ⟨p3 7 (lid := some 5) (ond := some 2), p3 6⟩                                -- 3:7 l5 b
  , ⟨p3 7 (lid := some 5) (ond := some 5), p3 15 (lid := some 1)⟩               -- 3:7 l5 e
  , ⟨p3 7 (lid := some 5) (ond := some 5), p3 15 (lid := some 2)⟩
  , ⟨p3 7 (lid := some 5) (ond := some 6), p3 17⟩ ] ++                          -- 3:7 l5 f
  -- 3:8a lid 1: "artikel 3:9, tweede lid onder f, h en j"
  [6, 8, 10].map (fun o => ⟨p3 8 1 (lid := some 1), p3 9 (lid := some 2) (ond := some o)⟩) ++
  -- 3:9 lid 1 c: "de artikelen 3:10, 3:13, aanhef en onder a, 3:14 eerste lid, 3:15 en
  -- 3:17, eerste lid, en tweede lid, aanhef en onderdeel b, aanhef en onder 1°"
  [ ⟨p3 9 (lid := some 1) (ond := some 3), p3 10⟩
  , ⟨p3 9 (lid := some 1) (ond := some 3), p3 13 (ond := some 1)⟩
  , ⟨p3 9 (lid := some 1) (ond := some 3), p3 14 (lid := some 1)⟩
  , ⟨p3 9 (lid := some 1) (ond := some 3), p3 15⟩
  , ⟨p3 9 (lid := some 1) (ond := some 3), p3 17 (lid := some 1)⟩
  , ⟨p3 9 (lid := some 1) (ond := some 3), p3 17 (lid := some 2) (ond := some 2) (sub := some 1)⟩
  ] ++
  -- 3:9 lid 1 e: "artikel 3:7, eerste lid, onder a tot en met i"
  (List.range 9).map (fun i => ⟨p3 9 (lid := some 1) (ond := some 5),
      p3 7 (lid := some 1) (ond := some (i + 1))⟩) ++
  [ ⟨p3 9 (lid := some 1) (ond := some 7), p3 4⟩                                -- 3:9 l1 g
  , ⟨p3 9 (lid := some 2) (ond := some 4), p3 9 (lid := some 1) (ond := some 3)⟩ -- 3:9 l2 d
  , ⟨p3 10, p3 8 (lid := some 1)⟩ ] ++                                          -- 3:10
  -- 3:11 lid 1: "de artikelen 3:3, 3:5, 3:6, 3:7, 3:8 en 3:15, derde lid"
  [3, 5, 6, 7, 8].map (fun n => ⟨p3 11 (lid := some 1), p3 n⟩) ++
  [ ⟨p3 11 (lid := some 1), p3 15 (lid := some 3)⟩
  -- 3:13 a: "artikel 3:8, eerste lid, onder e" en "onder i"
  , ⟨p3 13 (ond := some 1), p3 8 (lid := some 1) (ond := some 5)⟩
  , ⟨p3 13 (ond := some 1), p3 8 (lid := some 1) (ond := some 9)⟩
  -- 3:15 lid 2: "het eerste lid, onderdelen a en b"
  , ⟨p3 15 (lid := some 2), p3 15 (lid := some 1) (ond := some 1)⟩
  , ⟨p3 15 (lid := some 2), p3 15 (lid := some 1) (ond := some 2)⟩
  -- 3:15 lid 4: "het eerste en tweede lid"; lid 5: "het tweede lid"
  , ⟨p3 15 (lid := some 4), p3 15 (lid := some 1)⟩
  , ⟨p3 15 (lid := some 4), p3 15 (lid := some 2)⟩
  , ⟨p3 15 (lid := some 5), p3 15 (lid := some 2)⟩
  -- 3:17 lid 2 b 3°: "artikel 3:15, tweede lid, onder k"
  , ⟨p3 17 (lid := some 2) (ond := some 2) (sub := some 3), p3 15 (lid := some 2) (ond := some 11)⟩
  , ⟨p3 20, p3 19⟩                                                              -- 3:20
  , ⟨p3 21 (lid := some 3), p3 21 (lid := some 2)⟩ ]                            -- 3:21 l3

/-- De verwijzingen waarvan het doel niet bestaat. -/
def art3_verwijzingenKapot : List Verwijzing :=
  art3_verwijzingen.filter (fun v => !v.naar.bestaat)

/-- **Controle**: van alle genummerde verwijzingen in hoofdstuk 3 is er precies één kapot:
3:8a lid 1 verwijst naar artikel 3:9, tweede lid, onder **j** (het tiende onderdeel), maar
3:9 lid 2 heeft maar negen onderdelen (a t/m i). -/
@[verkeerdeVerwijzing in "3:8a" lid 1, staat "3:9" lid 2 onder "j", bedoeld onbekend]
theorem art3_verwijzingen_kapot :
    art3_verwijzingenKapot =
      [⟨p3 8 1 (lid := some 1), p3 9 (lid := some 2) (ond := some 10)⟩] := by
  decide

/-- Aantal gecontroleerde verwijzingen. -/
theorem art3_verwijzingen_aantal : art3_verwijzingen.length = 70 := by decide

/-- Elke verwijzing staat op een plek die bestaat, en geen staat dubbel in de lijst. -/
theorem art3_verwijzingen_vindplaats :
    art3_verwijzingen.all (·.van.bestaat) = true ∧ art3_verwijzingen.eraseDups = art3_verwijzingen := by
  decide +kernel

/-- 3:9 lid 2 loopt tot en met onder i: onderdeel i bestaat, onderdeel j niet. -/
theorem art3_9_lid2_tot_en_met_i :
    (p3 9 (lid := some 2) (ond := some 9)).bestaat = true ∧
    (p3 9 (lid := some 2) (ond := some 10)).bestaat = false := by decide

/-- 3:17 lid 2 onder b loopt van 1° tot en met 4°; een 0° of 5° is er niet, en onder a heeft geen cijfers. -/
theorem art3_17_lid2_subonderdelen :
    [0, 1, 4, 5].map (fun j => (p3 17 (lid := some 2) (ond := some 2) (sub := some j)).bestaat) = [false, true, true, false] ∧
    (p3 17 (lid := some 2) (ond := some 1) (sub := some 1)).bestaat = false := by decide

/-- 3:16 is gereserveerd: het artikel bestaat als nummer, maar heeft geen enkel lid. -/
theorem gereserveerd_3_16_heeft_geen_leden : opbouw ⟨3, 16, 0⟩ = some [] := rfl

end Wetgeving.APVNissewaard2020.H3
