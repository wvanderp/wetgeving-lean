import Wetgeving.Rijk.WetboekVanStrafvordering.Boek4.Leeftijdsgrens
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Wetboek van Strafvordering, Boek 5, titel 7: toezicht als alternatief voor voorlopige hechtenis in de EU (art. 5.7.1–5.7.20)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- De toezichtmaatregelen die kunnen worden overgenomen (art. 5.7.1 en 5.7.3). -/
@[artikel "5.7.1", artikel "5.7.3" 1, artikel "5.7.3" 2]
inductive Toezichtmaatregel where
  /-- a -/ | adreswijzigingMelden
  /-- b -/ | gebiedsverbod
  /-- c -/ | locatiegebod
  /-- d -/ | uitreisbeperking
  /-- e -/ | meldplicht
  /-- f -/ | contactverbod
  /-- g: alleen als Nederland haar bij algemene maatregel van bestuur aanwees. -/ | anders (aangewezen : Bool)
  deriving DecidableEq, Repr

@[artikel "5.7.3" 1, artikel "5.7.3" 2]
def Toezichtmaatregel.vatbaar : Toezichtmaatregel → Bool
  | .anders aangewezen => aangewezen
  | _ => true

/-- Een buitenlandse toezichtbeslissing (art. 5.7.5–5.7.10). -/
@[artikel "5.7.2" 1, artikel "5.7.5" 1, artikel "5.7.5" 2, artikel "5.7.10" 1]
structure Toezichtbeslissing where
  maatregelen : List Toezichtmaatregel
  woontInNederland : Bool
  stemtInMetTerugkeer : Bool
  /-- Art. 5.7.5 lid 2: verzoek van de betrokkene, voldoende binding en instemming van het openbaar ministerie. -/
  opVerzoekMetBinding : Bool := false
  certificaatInOrde : Bool := true
  neBisInIdem : Bool := false
  strafbaarInNederland : Bool := true
  lijstfeit : Bool := false
  /-- e: Nederland had rechtsmacht en het feit is naar Nederlands recht verjaard. -/
  verjaardMetRechtsmacht : Bool := false
  immuniteit : Bool := false
  leeftijd : Nat
  /-- h: overlevering bij niet-naleving zal waarschijnlijk worden geweigerd. -/
  overleveringOnwaarschijnlijk : Bool := false
  /-- Lid 4: de andere staat weet dat en trekt niet in. -/
  andereStaatAanvaardt : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5.7.3 en 5.7.5: voldoet de beslissing aan de voorwaarden? "Een of meer" maatregelen uit de lijst is genoeg. -/
@[artikel "5.7.3" 1, artikel "5.7.5" 1, artikel "5.7.5" 2]
def Toezichtbeslissing.voldoet (t : Toezichtbeslissing) : Bool :=
  t.maatregelen.any (·.vatbaar) && ((t.woontInNederland && t.stemtInMetTerugkeer) || t.opVerzoekMetBinding)

/-- **Art. 5.7.10: moet het openbaar ministerie weigeren?** Onder g gelden twaalf jaar, dezelfde grens als in art. 486. -/
@[artikel "5.7.10" 1, artikel "5.7.10" 2, artikel "5.7.10" 3, artikel "5.7.10" 4]
def Toezichtbeslissing.weigeren (t : Toezichtbeslissing) : Bool :=
  !t.certificaatInOrde || !t.voldoet || t.neBisInIdem || (!t.strafbaarInNederland && !t.lijstfeit) || t.verjaardMetRechtsmacht || t.immuniteit ||
    !art486_vervolgbaar t.leeftijd || (t.overleveringOnwaarschijnlijk && !t.andereStaatAanvaardt)

/-- Een elfjarige verdachte uit een land met een lagere leeftijdsgrens wordt hier niet onder toezicht gesteld. -/
example : ({ maatregelen := [.contactverbod], woontInNederland := true, stemtInMetTerugkeer := true, leeftijd := 11 } :
    Toezichtbeslissing).weigeren = true ∧ ({ maatregelen := [.contactverbod], woontInNederland := true, stemtInMetTerugkeer := true, leeftijd := 12 } :
    Toezichtbeslissing).weigeren = false := by decide

/-- Art. 5.7.4, 5.7.6 en 5.7.7: het openbaar ministerie beslist, op grond van een certificaat, zo nodig vertaald of aangevuld. -/
@[artikel "5.7.4" 1, artikel "5.7.4" 2, artikel "5.7.4" 3, artikel "5.7.6" 1, artikel "5.7.6" 2, artikel "5.7.6" 3, artikel "5.7.7" 1, artikel "5.7.7" 2,
  artikel "5.7.7" 3, artikel "5.7.7" 4]
def art5_7_7_inBehandeling (certificaatOntvangen echtheidVaststelbaar : Bool) : Bool := certificaatOntvangen && echtheidVaststelbaar

/-- Art. 5.7.8 lid 1: beslissen binnen achtentwintig dagen na ontvangst van het certificaat. -/
@[artikel "5.7.8" 1]
def art5_7_8_beslissenTot (ontvangst : Dag) : Dag := ontvangst + 28

/-- Art. 5.7.8 lid 2 en 3: uitstel alleen voor een vertaling, een aanvulling of uitzonderlijke omstandigheden. -/
@[artikel "5.7.8" 2, artikel "5.7.8" 3]
def art5_7_8_uitstel (vertaling aanvulling uitzonderlijk : Bool) : Bool := vertaling || aanvulling || uitzonderlijk

/-- Art. 5.7.9: een maatregel die ons recht niet kent wordt aangepast, maar nooit verzwaard. Zwaarte als getal. -/
@[artikel "5.7.9" 1, artikel "5.7.9" 2]
def art5_7_9_aanpassing (opgelegd aangepast : Nat) : Bool := decide (aangepast ≤ opgelegd)

/-- Art. 5.7.11 lid 1: uitvoeren als de andere staat niet binnen tien dagen na de kennisgeving intrekt. -/
@[artikel "5.7.11" 1]
def art5_7_11_uitvoerenVanaf (kennisgeving : Dag) : Dag := kennisgeving + 11

/-- **Er kunnen ruim vijf weken zonder toezicht verlopen**: achtentwintig dagen om te erkennen en tien om in te trekken. In die tijd is de verdachte vrij
en houdt geen van beide landen volgens deze titel toezicht hier. -/
theorem art5_7_11_gat (o : Nat) : art5_7_11_uitvoerenVanaf (art5_7_8_beslissenTot o) = (o + 39 : Nat) := rfl

/-- Art. 5.7.11 lid 2–4 en 5.7.12–5.7.14: de reclassering houdt toezicht en meldt niet-naleving; het openbaar ministerie meldt dat aan de andere staat, die
over de gevolgen beslist. -/
@[artikel "5.7.11" 2, artikel "5.7.11" 3, artikel "5.7.11" 4, artikel "5.7.12" 1, artikel "5.7.12" 2, artikel "5.7.13", artikel "5.7.14" 1,
  artikel "5.7.14" 2, artikel "5.7.14" 3]
def art5_7_14_wijzigingErkennen (m : Toezichtmaatregel) (afschriftOntvangen : Bool) : Bool := m.vatbaar && afschriftOntvangen

/-- Art. 5.7.15: wanneer het toezicht stopt: de andere staat reageert niet op herhaalde meldingen, beëindigt zelf, of de betrokkene woont niet meer hier of is
onvindbaar. -/
@[artikel "5.7.15" 1, artikel "5.7.15" 2]
def art5_7_15_beeindigen (meldingen : Nat) (binnenRedelijkeTermijnBeslist beeindigdDoorAndereStaat woontHierNiet onvindbaar : Bool) : Bool :=
  (decide (2 ≤ meldingen) && !binnenRedelijkeTermijnBeslist) || beeindigdDoorAndereStaat || woontHierNiet || onvindbaar

/-! ## Een Nederlandse schorsing in het buitenland (art. 5.7.16–5.7.20) -/

/-- Art. 5.7.2 lid 2 en 5.7.16: een Nederlands schorsingsbevel gaat naar het land waar de verdachte woont en waarheen hij wil terugkeren, of naar een ander land
dat instemt; altijd in opdracht van de rechter. -/
@[artikel "5.7.2" 2, artikel "5.7.16" 1, artikel "5.7.16" 2, artikel "5.7.16" 3]
def art5_7_16_toezenden (woontDaar wilTerug opVerzoek landStemtIn opdrachtRechter : Bool) : Bool :=
  opdrachtRechter && ((woontDaar && wilTerug) || (opVerzoek && landStemtIn))

/-- Art. 5.7.17: rechtstreeks, met certificaat in de juiste taal, en nooit aan meer dan een lidstaat tegelijk. -/
@[artikel "5.7.17" 1, artikel "5.7.17" 2, artikel "5.7.17" 3, artikel "5.7.17" 4, artikel "5.7.17" 5, artikel "5.7.17" 6]
def art5_7_17_inOrde (certificaat vertaald : Bool) (lidstaten : Nat) : Bool := certificaat && vertaald && lidstaten == 1

/-- Art. 5.7.18: intrekken binnen tien dagen na bericht over de maximumtermijn of de aanpassing daar. Past in de tien dagen van art. 5.7.11. -/
@[artikel "5.7.18" 1, artikel "5.7.18" 2]
def art5_7_18_intrekkenTot (kennisgeving : Dag) : Dag := kennisgeving + 10

theorem art5_7_18_past (k : Nat) : (art5_7_18_intrekkenTot k : Nat) < art5_7_11_uitvoerenVanaf k := by
  show k + 10 < k + 11; omega

/-- Art. 5.7.19 en 5.7.20: het Nederlandse toezicht staat stil zolang het andere land toezicht houdt. -/
@[artikel "5.7.19" 1, artikel "5.7.19" 2, artikel "5.7.20" 1, artikel "5.7.20" 2]
def art5_7_19_toezichtHier (toezichtDaarBeeindigd woontDaarNietMeer bevindtZichInNederland : Bool) : Bool :=
  toezichtDaarBeeindigd || woontDaarNietMeer || bevindtZichInNederland

end Wetgeving.WetboekVanStrafvordering
