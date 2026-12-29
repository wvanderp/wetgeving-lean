import Wetgeving.Rijk.WetJustitieleEnStrafvorderlijkeGegevens.H02.VerklaringOmtrentGedrag
import Wetgeving.Rijk.WetKwaliteitIncassodienstverlening.H02.Registratie

/-!
# Wet kwaliteit incassodienstverlening, hoofdstuk 3: naam, personeel en kwaliteit (art. 11–13)

Bron: BWBR0046685, toestand 1 oktober 2026. <https://wetten.overheid.nl/BWBR0046685/2026-10-01>

De nadere regels van art. 13 lid 7 staan in het Besluit en de Regeling kwaliteit incassodienstverlening. Die zijn nog niet uitgewerkt.
-/

namespace Wetgeving.WetKwaliteitIncassodienstverlening

open WetJustitieleEnStrafvorderlijkeGegevens (Verklaring art28_vog vogOpgesteldBinnen)

/-! ## Naam en contactgegevens (art. 11) -/

/-- Hoe iemand zich bij schuldenaren meldt. -/
@[artikel "11"]
structure Presentatie where
  /-- De naam staat in het register, of voor een deurwaarder of advocaat in zijn eigen register of op het tableau. -/
  naamInRegister : Bool
  /-- Alleen voor een incassobureau. -/
  registratiekenmerkVermeld : Bool := false
  /-- Lid 2: de contactgegevens kloppen met de werkelijkheid. -/
  contactgegevensKloppen : Bool
  /-- Lid 3: aan de schuldenaar is gemeld wie het werk doet. -/
  gemeldAanSchuldenaar : Bool
  deriving DecidableEq, Repr

/-- Art. 11: voldoet de presentatie? Een deurwaarder of advocaat heeft geen registratiekenmerk. -/
@[artikel "11" 1, artikel "11" 2, artikel "11" 3]
def art11_voldoet (b : Beroep) (p : Presentatie) : Bool :=
  p.naamInRegister && (b != .incassobureau || p.registratiekenmerkVermeld) && p.contactgegevensKloppen && p.gemeldAanSchuldenaar

vereist Advocatenwet art "16c" voor art11_voldoet omdat "art. 11 lid 1 onder b: de vermelding door een bezoekend advocaat"

/-- **Het kenmerk moet erbij**, anders overtreedt een geregistreerd bureau alsnog art. 11. -/
theorem art11_kenmerk (p : Presentatie) (h : p.registratiekenmerkVermeld = false) : art11_voldoet .incassobureau p = false ∧
    art11_voldoet .advocaat p = (p.naamInRegister && p.contactgegevensKloppen && p.gemeldAanSchuldenaar) := by
  have hb : (Beroep.advocaat != .incassobureau) = true := rfl
  simp [art11_voldoet, h, hb]

/-! ## Personeel (art. 12) -/

/-- Art. 1: een verklaring omtrent het gedrag volgens de Wjsg, of een document dat daarmee overeenkomt van het gezag in de staat van herkomst. -/
@[artikel "1"]
def art1_vog (v : Verklaring) : Bool := art28_vog v || (v.afgever == .buitenlandseAutoriteit && v.geenBezwarenGebleken)

/-- Art. 12 lid 1: "op het moment van de overlegging niet ouder dan drie maanden". -/
@[artikel "12" 1]
def art12_lid1_vogGeldig (v : Verklaring) (overgelegd : Dag) : Bool :=
  art1_vog v && decide (v.opgesteldOp ≤ overgelegd) && decide (overgelegd ≤ Kalender.maandenLater v.opgesteldOp 3)

/-- Art. 12 lid 1: wie contact heeft met schuldenaren of schuldeisers, of daar leiding aan geeft, begint pas na het overleggen van een goede verklaring. -/
@[artikel "12" 1]
def art12_lid1_magBeginnen (contactOfLeiding : Bool) (vog : Option (Verklaring × Dag)) (begin : Dag) : Bool :=
  !contactOfLeiding || vog.any fun (v, overgelegd) => art12_lid1_vogGeldig v overgelegd && decide (overgelegd ≤ begin)

/-- Art. 12 lid 2: een bestuurder begint pas als hij in het register staat. -/
@[artikel "12" 2]
def art12_lid2_bestuurderMagBeginnen (inRegister : Bool) : Bool := inRegister

/-- Voor een Nederlandse verklaring is dit dezelfde toets als die van de Wjsg met een termijn van drie maanden. -/
theorem art12_lid1_alsWjsg (v : Verklaring) (d : Dag) (h : v.afgever ≠ .buitenlandseAutoriteit) :
    art12_lid1_vogGeldig v d = vogOpgesteldBinnen 3 v d := by
  have hb : (v.afgever == .buitenlandseAutoriteit) = false := by cases ha : v.afgever <;> simp_all <;> rfl
  simp [art12_lid1_vogGeldig, vogOpgesteldBinnen, art1_vog, hb]

/-- **De verklaring moet vers zijn bij het overleggen, niet daarna.** Wie haar op tijd inlevert, mag maanden later beginnen en hoeft haar volgens de wet nooit
te vernieuwen. -/
theorem art12_lid1_eenmalig (v : Verklaring) (o b c : Nat) (h : b ≤ c) (hb : art12_lid1_magBeginnen true (some (v, o)) b = true) :
    art12_lid1_magBeginnen true (some (v, o)) c = true := by
  simp only [art12_lid1_magBeginnen, Bool.not_true, Bool.false_or, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨hb.1, Nat.le_trans hb.2 h⟩

/-- **Een nieuwe bestuurder moet wachten.** Voordat hij begint, moet hij in het register staan, en daarvoor toetst de minister hem eerst (art. 8 lid 2). Een beller
hoeft alleen een verklaring over te leggen. -/
theorem art12_lid2_eerstToetsen (inRegister : Bool) : (art12_lid2_bestuurderMagBeginnen inRegister = true ↔ inRegister = true) ∧
    art8_lid2_opnieuwToetsen (.bestuurder true) = true := by cases inRegister <;> decide

/-- Een boekhouder zonder klantcontact heeft geen verklaring nodig, een beller wel. -/
theorem art12_lid1_beller (d : Dag) : art12_lid1_magBeginnen false none d = true ∧ art12_lid1_magBeginnen true none d = false := ⟨rfl, rfl⟩

/-! ## Kwaliteit (art. 13) -/

/-- De eisen van art. 13 lid 1–5; of eraan is voldaan, is deels een oordeel. -/
@[artikel "13"]
inductive Kwaliteitseis where
  /-- Lid 1: voldoende vakbekwaam, en de vakbekwaamheid periodiek onderhouden. -/
  | vakbekwaamheid
  /-- Lid 2: inzicht in de opbouw van de vordering, zo goed mogelijk gespecificeerd, en alle wettelijke voorschriften in acht genomen. -/
  | inzichtInVordering
  /-- Lid 3: correcte omgang en afdoende informatie. -/
  | correcteOmgang
  /-- Lid 4: een deugdelijke inrichting en administratie. -/
  | inrichting
  /-- Lid 5: een klachtenregeling. -/
  | klachtenregeling
  /-- Lid 5: aangesloten bij een geschillenregeling. -/
  | geschillenregeling
  deriving DecidableEq, Repr

def Kwaliteitseis.alle : List Kwaliteitseis := [.vakbekwaamheid, .inzichtInVordering, .correcteOmgang, .inrichting, .klachtenregeling, .geschillenregeling]

/-- Art. 13 lid 1–6: aan elke eis is voldaan én schriftelijk vastgelegd hoe. -/
@[artikel "13" 1, artikel "13" 2, artikel "13" 3, artikel "13" 4, artikel "13" 5, artikel "13" 6]
def art13_voldoet (voldaan vastgelegd : Kwaliteitseis → Bool) : Bool := Kwaliteitseis.alle.all fun e => voldaan e && vastgelegd e

/-- **Goed werken is niet genoeg: het moet ook op papier staan.** Eén eis die niet is vastgelegd, is al een overtreding, en geen eis is vergeten. -/
theorem art13_opPapier (v p : Kwaliteitseis → Bool) (e : Kwaliteitseis) (h : p e = false) : art13_voldoet v p = false := by
  rw [Bool.eq_false_iff]
  intro ha
  have := List.all_eq_true.mp ha e (by cases e <;> decide)
  simp [h] at this

end Wetgeving.WetKwaliteitIncassodienstverlening
