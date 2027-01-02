import Basis.Verwijzing

/-!
# Besluit servicekosten, art. 1 en de bijlage: voor welke zaken en diensten de huurder servicekosten betaalt

Bron: BWBR0014932, toestand 1 januari 2027 (gewijzigd door Stb. 2026, 70, in werking door Stb. 2026, 82).
<https://wetten.overheid.nl/BWBR0014932/2027-01-01>

De lijst is sinds 2027 volledig: art. 237 lid 3 van Boek 7 BW kent geen andere servicekosten meer, en de woorden "in ieder geval" zijn uit art. 1 verdwenen.
-/

namespace Wetgeving.BesluitServicekosten

/-- De acht groepen zaken en diensten van de bijlage, met hun nummer. -/
@[artikel "1"]
inductive Servicepost where
  /-- 1: warm water, warmte en koude, voor de woning en de gemeenschappelijke ruimten, en de warmtemeters. -/
  | warmteEnKoude
  /-- 2: elektriciteit, gas en water, voor de woning (onder a) en de gemeenschappelijke ruimten (onder b), en de meters. -/
  | elektriciteitGasWater
  /-- 3: roerende zaken, zoals meubels. -/
  | roerendeZaken
  /-- 4: kleine herstellingen die de verhuurder voor de huurder doet. -/
  | kleineHerstellingen
  /-- 5: toezicht, beveiliging, post en vuil. -/
  | toezichtEnVuil
  /-- 6: het signaal voor radio, televisie, internet en de alarmtelefoon in de lift. -/
  | signaallevering
  /-- 7: een verzekering of een fonds, zoals een glasfonds. -/
  | verzekeringOfFonds
  /-- 8: de administratiekosten. -/
  | administratie
  /-- Wat niet in de bijlage staat. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 1: de afgesproken vergoeding voor wat in de bijlage staat, "wordt aangemerkt als servicekosten". -/
@[artikel "1"]
def Servicepost.aangewezen (p : Servicepost) : Bool := p != .andere

/-- **Alleen wat op de lijst staat, is servicekosten.** -/
theorem Servicepost.aangewezen_iff (p : Servicepost) : p.aangewezen = true ↔ p ≠ .andere := by cases p <;> decide

end Wetgeving.BesluitServicekosten
