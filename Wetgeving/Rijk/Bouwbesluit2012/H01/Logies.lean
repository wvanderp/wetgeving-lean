import Basis.Verwijzing
import Wetgeving.Rijk.BesluitBouwwerkenLeefomgeving.H01.Begrippen

/-!
# Bouwbesluit 2012, art. 1.1 leden 2 en 3: logiesgebouw en logiesverblijf

Toestand `BWBR0030461_2023-09-07_0`, de laatste vóór de intrekking per 1 januari 2024. APV 2:37a
onder a zondert van het begrip kamerverhuurbedrijf uit wat valt "onder het begrip logiesgebouw en/of
logiesverblijf als bedoeld in het Bouwbesluit". De APV is na de intrekking niet aangepast; de
verwijzing is gelezen als een verwijzing naar de laatst geldende tekst.
-/

namespace Wetgeving.Bouwbesluit2012

open Wetgeving.BesluitBouwwerkenLeefomgeving
  (Gebruiksfunctie bijlageI_logiesverblijf bijlageI_logiesgebouw)

/-- Feiten over een gebouw(deel) waarin kamers worden verhuurd. -/
structure Verhuurgebouw where
  /-- De gebruiksfuncties die in het gebouw(deel) voorkomen. -/
  functies : List Gebruiksfunctie
  /-- Functie van de verhuurde kamer zelf: wonen of logies ("recreatief verblijf of tijdelijk
  onderdak"). -/
  functieKamer : Gebruiksfunctie
  /-- De kamer is bestemd voor één persoon of een afzonderlijke groep. -/
  kamerVoorEenPersoonOfGroep : Bool := true
  /-- Aantal logiesverblijven in het gebouw(deel). -/
  logiesverblijven : Nat := 0
  /-- De logiesverblijven zijn aangewezen op een gezamenlijke verkeersroute. -/
  gezamenlijkeVerkeersroute : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1.1 lid 3, logiesverblijf: "voor een enkel persoon of een afzonderlijke groep personen
bestemd gedeelte van een logiesfunctie". -/
@[artikel "1.1" 3]
def art1_1_logiesverblijf (g : Verhuurgebouw) : Bool :=
  g.functieKamer == .logies && g.kamerVoorEenPersoonOfGroep

/-- Art. 1.1 lid 3, logiesgebouw: "gebouw of gedeelte van een gebouw, waarin meer dan een
logiesverblijf ligt, dat is aangewezen op een gezamenlijke verkeersroute". Anders dan het Bbl eist
het Bouwbesluit niet dat er alleen logiesfuncties zijn. -/
@[artikel "1.1" 3]
def art1_1_logiesgebouw (g : Verhuurgebouw) : Bool :=
  decide (1 < g.logiesverblijven) && g.gezamenlijkeVerkeersroute

/-- Koppelpunt voor APV 2:37a onder a: de kamer valt onder het begrip logiesgebouw en/of
logiesverblijf. -/
@[artikel "1.1"]
def art1_1_valtOnderLogies (g : Verhuurgebouw) : Bool :=
  art1_1_logiesverblijf g || art1_1_logiesgebouw g

/-- Ieder logiesgebouw van het Bbl is er ook een volgens het Bouwbesluit 2012. -/
theorem art1_1_logiesgebouw_bbl (g : Verhuurgebouw)
    (h : bijlageI_logiesgebouw g.functies g.logiesverblijven g.gezamenlijkeVerkeersroute = true) :
    art1_1_logiesgebouw g = true := by
  simp only [bijlageI_logiesgebouw, Bool.and_eq_true] at h
  simp [art1_1_logiesgebouw, h.2, decide_eq_true_eq.mp h.1.2]

/-- Het omgekeerde geldt niet: een pand met twee logieskamers en ook gewone woningen is alleen
volgens het Bouwbesluit een logiesgebouw. Een woonkamer in dat pand is dan voor APV 2:37a geen
kamerverhuurbedrijf; onder het Bbl zou dat wel zo zijn. -/
theorem art1_1_logiesgebouw_ruimer_dan_bbl :
    let g : Verhuurgebouw := { functies := [.woon, .logies], functieKamer := .woon,
                               logiesverblijven := 2 }
    art1_1_valtOnderLogies g = true ∧
      bijlageI_logiesgebouw g.functies g.logiesverblijven g.gezamenlijkeVerkeersroute = false ∧
      bijlageI_logiesverblijf g.functieKamer g.kamerVoorEenPersoonOfGroep = false := by decide

/-- Een studentenhuis (alleen wonen) valt niet onder logies en kan dus een kamerverhuurbedrijf zijn;
een hotelkamer valt er wel onder. -/
example :
    art1_1_valtOnderLogies { functies := [.woon], functieKamer := .woon } = false ∧
    art1_1_valtOnderLogies { functies := [.logies], functieKamer := .logies,
                             logiesverblijven := 12 } = true := by decide

end Wetgeving.Bouwbesluit2012
