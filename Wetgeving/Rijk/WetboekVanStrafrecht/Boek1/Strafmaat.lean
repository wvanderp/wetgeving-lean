import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straffen

/-!
# Wetboek van Strafrecht, Boek 1, titel II: strafmaxima en strafverhoging (art. 9, 10, 18 en 61)

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>

Boek 2 en 3 leggen per artikel vast welke straf is bedreigd (`Strafbedreiging`). Hier staat wat daaruit volgt: het
maximum in dagen en euro's, en hoe een verhoging met een derde of de helft uitpakt binnen de grenzen van art. 10 en 18.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-! ## Art. 10: gevangenisstraf -/

/-- Art. 10 lid 2: ten minste een dag. -/
@[artikel "10" 2]
def art10_lid2_minimumDagen : Nat := 1

/-- Art. 10 lid 2: de tijdelijke gevangenisstraf duurt ten hoogste vijfentwintig jaren. -/
@[artikel "10" 2]
def art10_lid2_maximum : Nat := jaar 25

/-- Art. 10 lid 4: nooit langer dan dertig jaren. -/
@[artikel "10" 4]
def art10_lid4_maximum : Nat := jaar 30

/-- Art. 10 lid 3: waarom een tijdelijke gevangenisstraf langer mag duren dan vijfentwintig jaren. -/
@[artikel "10" 3]
inductive LangerDan25 where
  /-- Op het misdrijf staat levenslange of tijdelijke gevangenisstraf ter keuze van de rechter. -/
  | keuzeLevenslang
  | samenloopMisdrijven
  | terroristischMisdrijf
  | herhaling
  /-- Art. 44: schending van een bijzondere ambtsplicht. -/
  | ambtsplicht
  deriving DecidableEq, Repr

/-- Art. 10 lid 2–4: de langste tijdelijke gevangenisstraf in dagen. -/
@[artikel "10" 2, artikel "10" 3, artikel "10" 4]
def art10_maximum (grond : Option LangerDan25) : Nat :=
  if grond.isSome then art10_lid4_maximum else art10_lid2_maximum

/-- Het maximum van de tijdelijke gevangenisstraf die op een misdrijf is gesteld, in dagen. -/
@[artikel "10" 3]
def Gevangenisstraf.maximum : Gevangenisstraf → Nat
  | .levenslang => art10_maximum (some .keuzeLevenslang)
  | .tijdelijk d => d

/-- "Waarop een gevangenisstraf van `n` jaren of meer is gesteld". Levenslang telt altijd mee. -/
def Strafbedreiging.jarenOfMeer (s : Strafbedreiging) (n : Nat) : Bool :=
  s.gevangenisstraf.any fun g => decide (jaar n ≤ g.maximum)

/-- Is levenslange gevangenisstraf op het feit gesteld? -/
def Strafbedreiging.levenslang (s : Strafbedreiging) : Bool := s.gevangenisstraf == some .levenslang

/-! ## Strafverhoging -/

/-- Verhoog een duur met een derde. -/
def metDerde (d : Nat) : Nat := d + d / 3

/-- Verhoog een duur met de helft. -/
def metHelft (d : Nat) : Nat := d + d / 2

/-- Verander alleen de tijdelijke gevangenisstraf. -/
def Strafbedreiging.pasGevangenisstrafAan (s : Strafbedreiging) (f : Nat → Nat) : Strafbedreiging :=
  { s with gevangenisstraf := s.gevangenisstraf.map fun
      | .levenslang => .levenslang
      | .tijdelijk d => .tijdelijk (f d) }

/-- "De gevangenisstraf kan met een derde worden verhoogd". Zonder grond uit art. 10 lid 3 blijft vijfentwintig jaren
de grens. -/
@[artikel "10" 2]
def Strafbedreiging.derdeHoger (s : Strafbedreiging) : Strafbedreiging :=
  s.pasGevangenisstrafAan fun d => min (metDerde d) (max d art10_lid2_maximum)

/-- "De op het misdrijf gestelde gevangenisstraf kan met … jaren worden verhoogd" (art. 254). Ook hier blijft vijfentwintig jaren de
grens. -/
@[artikel "10" 2]
def Strafbedreiging.jarenHoger (s : Strafbedreiging) (n : Nat) : Strafbedreiging :=
  s.pasGevangenisstrafAan fun d => min (d + jaar n) (max d art10_lid2_maximum)

/-- "Wordt de op het feit gestelde gevangenisstraf met een derde verhoogd", bij een misdrijf dat een terroristisch
misdrijf voorbereidt of gemakkelijk maakt. Dat is zelf geen terroristisch misdrijf (art. 83b), dus art. 10 lid 3 tilt
de grens niet op. -/
@[artikel "10" 2]
def Strafbedreiging.terroristischVoorbereidend (s : Strafbedreiging) : Strafbedreiging := s.derdeHoger

/-- "Wordt de op het feit gestelde gevangenisstraf met de helft verhoogd", bij een terroristisch oogmerk. De grens is
dan dertig jaren. -/
@[artikel "10" 3]
def Strafbedreiging.helftHoger (s : Strafbedreiging) : Strafbedreiging :=
  s.pasGevangenisstrafAan fun d => min (metHelft d) (art10_maximum (some .terroristischMisdrijf))

/-- De verzwaring van art. 114a, 120a, 130a, 176a, 304a en 415a: met de helft verhoogd, en levenslang of dertig jaren
"indien op het misdrijf een tijdelijke gevangenisstraf van ten hoogste vijftien jaren is gesteld". Gelezen als: het
maximum is precies vijftien jaren. Letterlijk zou elke lagere straf ook levenslang worden, en bleef er van de verhoging
met de helft niets over. -/
@[artikel "10" 3]
def Strafbedreiging.terroristischVerzwaard (s : Strafbedreiging) : Strafbedreiging :=
  if s.gevangenisstraf == some (.tijdelijk (jaar 15)) then { s with gevangenisstraf := some .levenslang } else s.helftHoger

/-- Vijftien jaar wordt levenslang, twaalf jaar wordt achttien jaar. -/
example : (gevangenisOfBoete (jaar 15) .vijfde).terroristischVerzwaard = levenslangOfBoete ∧
    (gevangenisOfBoete (jaar 12) .vijfde).terroristischVerzwaard = gevangenisOfBoete (jaar 18) .vijfde := by decide

/-! ## Het maximum in een concreet geval -/

/-- De hoogste straffen die voor een feit kunnen worden opgelegd: vrijheidsstraffen in dagen, de boete in euro's. -/
structure Strafmaxima where
  levenslang : Bool := false
  gevangenisstraf : Option Nat := none
  hechtenis : Option Nat := none
  geldboete : Nat
  deriving DecidableEq, Repr

/-- De maxima bij een strafbedreiging, voor een natuurlijk persoon. -/
@[artikel "10", artikel "18", artikel "23"]
def Strafbedreiging.maxima (s : Strafbedreiging) (soort : Feitsoort) : Strafmaxima where
  levenslang := s.levenslang
  gevangenisstraf := s.gevangenisstraf.map (·.maximum)
  hechtenis := s.hechtenis.map (·.inDagen)
  geldboete := s.maximumGeldboete soort

/-- Verminder alle hoofdstraffen tot een deel, bijvoorbeeld twee derde. Levenslang valt weg. -/
def Strafmaxima.deel (m : Strafmaxima) (teller noemer : Nat) (bijLevenslang : Nat) : Strafmaxima where
  gevangenisstraf := if m.levenslang then some bijLevenslang else m.gevangenisstraf.map (· * teller / noemer)
  hechtenis := m.hechtenis.map (· * teller / noemer)
  geldboete := m.geldboete * teller / noemer

/-! ## Art. 9: combinaties van straffen -/

/-- Art. 9 lid 3: naast gevangenisstraf, hechtenis of een taakstraf kan ook een geldboete worden opgelegd. Vervangende
hechtenis telt daarbij niet als hechtenis. -/
@[artikel "9" 3]
def art9_lid3_boeteErnaast (hoofdstraf : Hoofdstraf) (vervangend : Bool := false) : Bool :=
  hoofdstraf != .geldboete && !vervangend

/-- Art. 9 lid 4: naast een vrijheidsstraf kan een taakstraf, als het onvoorwaardelijke deel hoogstens zes maanden
duurt. -/
@[artikel "9" 4]
def art9_lid4_taakstrafErnaast (hoofdstraf : Hoofdstraf) (onvoorwaardelijkDagen : Nat) (vervangend : Bool := false) :
    Bool :=
  hoofdstraf.vrijheidsstraf && !vervangend && decide (onvoorwaardelijkDagen ≤ maand 6)

/-- Art. 9 lid 5: een bijkomende straf kan alleen als de wet haar toelaat, maar dan ook zonder hoofdstraf. -/
@[artikel "9" 5]
def art9_lid5_bijkomend (wetLaatToe : Bool) (_hoofdstraf : Option Hoofdstraf) : Bool := wetLaatToe

/-! ## Art. 61: welke straf is zwaarder? -/

/-- Art. 61 lid 1: de volgorde van art. 9 bepaalt welke soort zwaarder is. -/
@[artikel "61" 1]
def Hoofdstraf.rang : Hoofdstraf → Nat
  | .gevangenisstraf => 4
  | .hechtenis => 3
  | .taakstraf => 2
  | .geldboete => 1

/-- Art. 61 lid 2 en 3: de zwaarste hoofdstraf van een strafbepaling, als soort en maximum. Levenslang gaat boven
tijdelijk. -/
@[artikel "61" 2, artikel "61" 3]
def Strafbedreiging.zwaarste (s : Strafbedreiging) (soort : Feitsoort) : Hoofdstraf × Nat :=
  match s.gevangenisstraf, s.hechtenis with
  | some .levenslang, _ => (.gevangenisstraf, jaar 30 + 1)
  | some (.tijdelijk d), _ => (.gevangenisstraf, d)
  | none, some h => (.hechtenis, h.inDagen)
  | none, none => (.geldboete, s.maximumGeldboete soort)

/-- Art. 61: is de eerste straf ten minste even zwaar als de tweede? -/
@[artikel "61" 1, artikel "61" 3]
def zwaarderOfGelijk (a b : Hoofdstraf × Nat) : Bool :=
  decide (b.1.rang < a.1.rang) || (a.1 == b.1 && decide (b.2 ≤ a.2))

/-- Art. 61 lid 4: de duur vergelijk je naar het maximum, ook tussen gevangenisstraf en hechtenis. -/
@[artikel "61" 4]
def art61_lid4_langsteDuur (m : Strafmaxima) : Nat := max (m.gevangenisstraf.getD 0) (m.hechtenis.getD 0)

/-- **De zwaarste straf hoeft niet de langste te zijn.** Een maand gevangenisstraf is zwaarder dan een jaar hechtenis
(lid 1), maar korter (lid 4). -/
theorem art61_zwaarderMaarKorter :
    zwaarderOfGelijk (Strafbedreiging.zwaarste (gevangenisOfBoete (maand 1) .eerste) .misdrijf)
      (Strafbedreiging.zwaarste (hechtenisOfBoete (.maanden 12) .vierde) .misdrijf) = true ∧
    art61_lid4_langsteDuur ((gevangenisOfBoete (maand 1) .eerste).maxima .misdrijf) <
      art61_lid4_langsteDuur ((hechtenisOfBoete (.maanden 12) .vierde).maxima .misdrijf) := by decide

end Wetgeving.WetboekVanStrafrecht
