import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Verwantschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging

/-!
# Burgerlijk Wetboek Boek 3, titel 2: benadeling van schuldeisers, de pauliana (art. 3:45–3:48)

Bron: BWBR0005291, toestand 25 juni 2023 (`BWBR0005291_2023-06-25_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0005291/2024-02-09>

De benadeelde schuldeiser moet bewijzen dat de schuldenaar het wist of behoorde te weten, en bij een handeling die niet om niet is ook de wederpartij. Bij verdachte handelingen in het laatste jaar draait art. 3:46 of 3:47 die bewijslast om. De
curator in een faillissement heeft een eigen pauliana in de Faillissementswet.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Nauwe banden (art. 3:46 lid 1 onder 3°–6° en lid 2–5) -/

/-- Een kring rond een natuurlijk persoon. Lid 2: een geregistreerde partner of levensgezel staat gelijk met een echtgenoot. Lid 3: een pleegkind is wie duurzaam als eigen kind is verzorgd en opgevoed. -/
@[artikel "3:46" 2, artikel "3:46" 3]
inductive NaasteVanPersoon where
  | persoonZelf
  | echtgenootPartnerOfLevensgezel
  | pleegkind (duurzaamAlsEigenKind : Bool)
  | verwant (v : Verwantschap)
  | ander
  deriving DecidableEq, Repr

/-- Echtgenoot, pleegkind, of bloed- of aanverwant tot in de derde graad. Leeskeuze: "tot in de derde graad" is tot en met de derde graad. -/
@[artikel "3:46" 1, artikel "3:46" 2, artikel "3:46" 3]
def NaasteVanPersoon.inKring : NaasteVanPersoon → Bool
  | .echtgenootPartnerOfLevensgezel => true
  | .pleegkind duurzaam => duurzaam
  | .verwant v => v.totEnMet 3
  | .persoonZelf | .ander => false

/-- De band van een persoon met een rechtspersoon. Lid 4: wie het minder dan een jaar voor de handeling was, telt mee. Lid 5: is de bestuurder van een rechtspersoon-bestuurder zelf een rechtspersoon, dan staat die gelijk met de rechtspersoon-bestuurder. -/
@[artikel "3:46" 4, artikel "3:46" 5]
structure Rechtspersoonband where
  bestuurder : Bool := false
  commissaris : Bool := false
  /-- Procent van het geplaatste kapitaal, rechtstreeks of middellijk, samen met de kring. -/
  kapitaalProcent : Nat := 0
  deriving DecidableEq, Repr

def Rechtspersoonband.helft (b : Rechtspersoonband) : Bool := decide (50 ≤ b.kapitaalProcent)

/-- De wederpartij van de schuldenaar, zoals art. 3:46 lid 1 onder 3° tot en met 6° haar indeelt. -/
@[artikel "3:46" 1]
inductive Wederpartijband where
  /-- 3° a: de schuldenaar is een mens en handelt met een naaste. -/
  | naaste (n : NaasteVanPersoon)
  /-- 3° b: met een rechtspersoon waarin hij of zijn kring bestuurder of commissaris is of de helft heeft. -/
  | eigenRechtspersoon (b : Rechtspersoonband)
  /-- 4°: de schuldenaar is een rechtspersoon en handelt met een mens (`zelf`) die, of wiens kring, zo'n band met haar heeft. Onder a telt een bestuurder of commissaris zelf en zijn kring, onder b en c de helft van het kapitaal. -/
  | mensAchterRechtspersoon (n : NaasteVanPersoon) (band : Rechtspersoonband)
  /-- 5° a: de ene rechtspersoon is bestuurder van de andere. -/
  | rechtspersoonBestuurt
  /-- 5° b: een bestuurder (mens) van de ene, of zijn kring, is bestuurder van de andere. -/
  | gedeeldeBestuurder
  /-- 5° c en d: de helft van het kapitaal in handen van dezelfde kring of rechtspersoon. -/
  | gedeeldKapitaal (procent : Nat)
  /-- 6° -/
  | groepsmaatschappij
  | buitenstaander
  deriving DecidableEq, Repr

@[artikel "3:46" 1]
def Wederpartijband.nauw : Wederpartijband → Bool
  | .naaste n => n.inKring
  | .eigenRechtspersoon b => b.bestuurder || b.commissaris || b.helft
  | .mensAchterRechtspersoon n b => (n == .persoonZelf || n.inKring) && (b.bestuurder || b.commissaris || b.helft)
  | .rechtspersoonBestuurt | .gedeeldeBestuurder | .groepsmaatschappij => true
  | .gedeeldKapitaal p => decide (50 ≤ p)
  | .buitenstaander => false

/-! ## De vordering (art. 3:45–3:48) -/

/-- Een handeling die schuldeisers kan benadelen. Art. 3:48: schuldenaar is ook wie met zijn goed instaat voor de schuld van een ander. -/
@[artikel "3:45" 1, artikel "3:46" 1, artikel "3:48"]
structure Benadelingshandeling where
  zijdigheid : Zijdigheid := .meerzijdig
  omNiet : Bool := false
  /-- De schuldenaar was tot de handeling niet verplicht. -/
  onverplicht : Bool := true
  benadeeldInVerhaal : Bool := true
  /-- Verricht binnen een jaar voor het inroepen, zonder dat de schuldenaar zich al eerder daartoe had verplicht. -/
  binnenJaar : Bool := false
  /-- 1°: de schuldenaar geeft aanmerkelijk meer dan hij krijgt. -/
  waardeOnevenredig : Bool := false
  /-- 2°: betaling van of zekerheid voor een nog niet opeisbare schuld. -/
  nietOpeisbareSchuld : Bool := false
  band : Wederpartijband := .buitenstaander
  deriving DecidableEq, Repr

/-- Art. 3:46 lid 1: vermoeden van wetenschap aan beide zijden. -/
@[artikel "3:46" 1]
def Benadelingshandeling.vermoedenBeiden (b : Benadelingshandeling) : Bool := b.binnenJaar && ((b.zijdigheid == .meerzijdig && b.waardeOnevenredig) || b.nietOpeisbareSchuld || b.band.nauw)

/-- Art. 3:47: bij een handeling om niet in het laatste jaar wordt de wetenschap van de schuldenaar vermoed. Anders dan art. 3:46 vraagt dit artikel niet dat hij zich niet eerder had verplicht; onverplicht moet de handeling al zijn door art. 3:45. -/
@[artikel "3:47"]
def Benadelingshandeling.vermoedenSchuldenaar (b : Benadelingshandeling) : Bool := b.vermoedenBeiden || (b.omNiet && b.binnenJaar)

/-- Wat over de wetenschap vaststaat: bewezen, weerlegd of geen van beide. -/
structure Bewijs where
  bewezen : Bool := false
  weerlegd : Bool := false
  deriving DecidableEq, Repr

def Bewijs.vast (b : Bewijs) (vermoed : Bool) : Bool := b.bewezen || (vermoed && !b.weerlegd)

/-- Art. 3:45 lid 1 en 2: kan een benadeelde schuldeiser vernietigen? De wetenschap van de wederpartij is alleen nodig als de handeling niet om niet is en meerzijdig of gericht is. Of de vordering voor of na de handeling ontstond, maakt niet uit. -/
@[artikel "3:45" 1, artikel "3:45" 2, artikel "3:46" 1, artikel "3:47"]
def Benadelingshandeling.vernietigbaar (b : Benadelingshandeling) (schuldenaar wederpartij : Bewijs) : Bool :=
  b.onverplicht && b.benadeeldInVerhaal && schuldenaar.vast b.vermoedenSchuldenaar && (b.omNiet || b.zijdigheid == .eenzijdigOngericht || wederpartij.vast b.vermoedenBeiden)

/-- **Je huis aan een vriend verkopen of schenken aan dezelfde vriend: bij de gift doet diens onwetendheid er niet toe.** -/
theorem art3_45_gift (s w : Bewijs) (hs : s.bewezen = true) (hw : w.bewezen = false) :
    Benadelingshandeling.vernietigbaar { omNiet := true } s w = true ∧ Benadelingshandeling.vernietigbaar {} s w = false := by
  simp [Benadelingshandeling.vernietigbaar, Bewijs.vast, hs, hw, Benadelingshandeling.vermoedenBeiden]

/-- **Verkoop aan een neef is niet verdacht, aan een oom wel**: een volle neef is verwant in de vierde graad, een oom in de derde. -/
theorem art3_46_neef : (Wederpartijband.naaste (.verwant ⟨2, 2⟩)).nauw = false ∧ (Wederpartijband.naaste (.verwant ⟨2, 1⟩)).nauw = true := by decide

/-- **Een verplichte betaling is met art. 3:45 nooit aan te tasten**, hoe goed beide partijen de gevolgen ook kenden. (Art. 47 Faillissementswet kent dat in faillissement wel.) -/
theorem art3_45_verplicht (b : Benadelingshandeling) (h : b.onverplicht = false) (s w : Bewijs) : b.vernietigbaar s w = false := by simp [Benadelingshandeling.vernietigbaar, h]

vereist Faillissementswet art "42" voor Benadelingshandeling.vernietigbaar omdat "de pauliana van de curator, naast art. 3:45"

/-- Art. 3:45 lid 3: hoeveel een bevoordeelde te goeder trouw na vernietiging van een handeling om niet moet teruggeven: alleen waarmee hij nog gebaat is, als hij aantoont dat hij de rest niet meer heeft. Bedragen in euro. -/
@[artikel "3:45" 3]
def art3_45_teruggave (ontvangen nogGebaat : Nat) (teGoederTrouw : Bool) : Nat := if teGoederTrouw then min ontvangen nogGebaat else ontvangen

/-- Art. 3:45 lid 4: de vernietiging werkt alleen voor deze schuldeiser en niet verder dan zijn benadeling. Een gewone vernietiging werkt tegen iedereen (art. 3:53). -/
@[artikel "3:45" 4]
def art3_45_omvang (waardeHandeling onverhaalbaar : Nat) : Nat := min waardeHandeling onverhaalbaar

theorem art3_45_nooitMeer (w o : Nat) : art3_45_omvang w o ≤ o ∧ art3_45_omvang w o ≤ w := ⟨Nat.min_le_right _ _, Nat.min_le_left _ _⟩

/-- Art. 3:45 lid 5: een derde die het goed te goeder trouw van de wederpartij kreeg: betaalde hij, dan houdt hij het; kreeg hij het om niet, dan houdt hij het voor zover hij bewijst er niet mee gebaat te zijn. -/
@[artikel "3:45" 5]
def art3_45_derdeHoudt (teGoederTrouw omNiet nietGebaatBewezen : Bool) : Bool := teGoederTrouw && (!omNiet || nietGebaatBewezen)

end Wetgeving.BurgerlijkWetboek
