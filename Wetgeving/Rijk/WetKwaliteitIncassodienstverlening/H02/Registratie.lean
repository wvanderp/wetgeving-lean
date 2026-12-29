import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.Dienstenwet.H05.Fictie
import Wetgeving.Rijk.WetKwaliteitIncassodienstverlening.H01.Reikwijdte

/-!
# Wet kwaliteit incassodienstverlening, hoofdstuk 2: het register, het verbod en de aanvraag (art. 3–5 en 8)

Bron: BWBR0046685, toestand 1 oktober 2026. <https://wetten.overheid.nl/BWBR0046685/2026-10-01>
-/

namespace Wetgeving.WetKwaliteitIncassodienstverlening

/-! ## Het register (art. 3) -/

/-- Hoe iemand in het register staat. -/
@[artikel "3" 1, artikel "3" 6]
inductive Registerstand where
  | nooitGeregistreerd
  | geregistreerd
  | geschorst
  | doorgehaald
  /-- Art. 3 lid 6: vervallen omdat de kosten van art. 20 lid 1 onder a niet of niet op tijd zijn betaald. -/
  | vervallen
  deriving DecidableEq, Repr

/-- Een registratie die niet is geschorst. -/
def Registerstand.inOrde (r : Registerstand) : Bool := r == .geregistreerd

/-- Art. 3 lid 6: de registratie vervalt vanzelf als de jaarlijkse kosten niet op tijd zijn betaald. Er is geen besluit voor nodig. -/
@[artikel "3" 6]
def art3_lid6_stand (r : Registerstand) (kostenOpTijdVoldaan : Bool) : Registerstand :=
  if r.inOrde || r == .geschorst then (if kostenOpTijdVoldaan then r else .vervallen) else r

/-- Wat er in het register staat (art. 3 lid 2). -/
@[artikel "3" 2]
inductive Registergegeven where
  /-- a -/ | datumEnKenmerk
  /-- b -/ | handelsnamen
  /-- c -/ | naamEnContactgegevens
  /-- d -/ | bestuurders
  /-- e -/ | wijziging
  /-- f -/ | bestuurlijkeSanctie
  /-- g; `loopt`: de schorsing is nog niet opgeheven. -/ | schorsing (loopt : Bool)
  /-- h -/ | doorhaling (onherroepelijk : Bool)
  /-- i -/ | vervallen
  deriving DecidableEq, Repr

/-- Art. 3 lid 5: wat de minister in ieder geval op een website bekendmaakt. -/
@[artikel "3" 5]
def art3_lid5_openbaar : Registergegeven → Bool
  | .datumEnKenmerk | .handelsnamen | .naamEnContactgegevens => true
  | .schorsing loopt => loopt
  | .doorhaling onherroepelijk => !onherroepelijk
  | .bestuurders | .wijziging | .bestuurlijkeSanctie | .vervallen => false

/-- **Een boete hoeft niet op de website, een lopende schorsing wel.** Een schuldenaar kan dus zien of hij hoeft te betalen (art. 18), maar niet of het
bureau eerder is beboet. -/
theorem art3_lid5_boeteNietOpenbaar : art3_lid5_openbaar .bestuurlijkeSanctie = false ∧ art3_lid5_openbaar (.schorsing true) = true ∧
    art3_lid5_openbaar (.schorsing false) = false ∧ art3_lid5_openbaar (.doorhaling true) = false := by decide

vereist AVG art "4" voor Registergegeven omdat "art. 3 lid 3: de minister is verwerkingsverantwoordelijke en kan een verwerker aanwijzen"

/-! ## Het verbod (art. 4) -/

/-- Wie geld int: een gewoon bureau, of iemand van art. 4 lid 2. -/
@[artikel "4" 2]
inductive Beroep where
  | incassobureau
  /-- Onder a: een (waarnemend, kandidaat- of toegevoegd) gerechtsdeurwaarder die ambtshandelingen mag verrichten. -/
  | gerechtsdeurwaarder
  /-- Onder b: een advocaat op het tableau, of een bezoekend advocaat van art. 16b Advocatenwet. -/
  | advocaat
  deriving DecidableEq, Repr

vereist Gerechtsdeurwaarderswet voor Beroep omdat "art. 4 lid 2 onder a: wie ambtshandelingen mag verrichten"
vereist Advocatenwet art "16b" voor Beroep omdat "art. 4 lid 2 onder b: de bezoekende advocaat"

/-- Degene die het incassowerk verricht of aanbiedt. -/
structure Verrichter where
  beroep : Beroep := .incassobureau
  stand : Registerstand := .nooitGeregistreerd
  deriving DecidableEq, Repr

/-- Art. 4: mag deze verrichter het werk doen, wat de registratie betreft? -/
@[artikel "4" 1, artikel "4" 2]
def Verrichter.bevoegd (v : Verrichter) : Bool := v.beroep != .incassobureau || v.stand.inOrde

/-- **Art. 4 lid 1**: verboden zonder registratie, of met een geschorste, voor werk dat onder de wet valt. -/
@[artikel "4" 1]
def art4_verboden (valtOnderWet : Bool) (v : Verrichter) : Bool := valtOnderWet && !v.bevoegd

/-- **Alleen een registratie die in orde is, helpt een incassobureau.** Een vergeten rekening is genoeg om het werk te moeten staken. -/
theorem art4_bureau (r : Registerstand) : (art4_verboden true { stand := r } = false ↔ r = .geregistreerd) ∧
    art4_verboden true { stand := art3_lid6_stand r false } = true := by cases r <;> decide

/-- Een deurwaarder of advocaat heeft geen registratie nodig. -/
theorem art4_lid2_vrij (w : Bool) (r : Registerstand) : art4_verboden w ⟨.gerechtsdeurwaarder, r⟩ = false ∧ art4_verboden w ⟨.advocaat, r⟩ = false := by
  cases w <;> cases r <;> decide

/-! ## De beslistermijn (art. 5 lid 3) -/

/-- Art. 5 lid 3: de laatste dag voor de beslissing, dertien weken na de ontvangst. Valt die in een weekend of op een feestdag, dan schuift zij op
(Algemene termijnenwet). -/
@[artikel "5" 3]
def art5_lid3_uiterlijk (ontvangen : Dag) : Option Dag := AlgemeneTermijnenwet.einddag ontvangen (.weken 13)

/-- Art. 5 lid 3, tweede zin: "is paragraaf 4.1.3.3. van de Algemene wet bestuursrecht niet van toepassing". -/
@[artikel "5" 3]
def art5_lid3_regeling : Dienstenwet.Regeling := .nietVanToepassing

/-- **Zwijgt de minister te lang, dan is het bureau nog niet geregistreerd.** Zonder deze zin had de Dienstenwet wel een registratie van rechtswege
gegeven. -/
theorem art5_lid3_geenStilzwijgendeRegistratie (dienst eu : Bool) : Dienstenwet.art28_fictieVanToepassing dienst eu art5_lid3_regeling = false ∧
    Dienstenwet.art28_fictieVanToepassing true false .zwijgt = true := ⟨rfl, rfl⟩

/-- De minister heeft altijd ten minste dertien volle weken. -/
theorem art5_lid3_minstens (o e : Nat) (h : art5_lid3_uiterlijk o = some e) : o + 91 ≤ e :=
  AlgemeneTermijnenwet.einddag_nietVroeger o 13 e h

/-! ## Wijziging (art. 8) -/

/-- Art. 8 lid 1: wat er op aanvraag kan worden gewijzigd. -/
@[artikel "8" 1]
inductive Wijziging where
  /-- a -/ | naam (erbij : Bool)
  /-- b -/ | contactgegevens
  /-- c -/ | bestuurder (erbij : Bool)
  deriving DecidableEq, Repr

/-- Art. 8 lid 2, tweede zin: de toets van art. 6 en 7 geldt alleen bij een toevoeging als bedoeld onder a of c. -/
@[artikel "8" 2]
def art8_lid2_opnieuwToetsen : Wijziging → Bool
  | .naam erbij | .bestuurder erbij => erbij
  | .contactgegevens => false

/-- **Een nieuwe bestuurder wordt getoetst, een vertrekkende niet.** -/
theorem art8_lid2_bestuurder (w : Wijziging) : art8_lid2_opnieuwToetsen w = true ↔ w = .naam true ∨ w = .bestuurder true := by
  cases w with
  | contactgegevens => decide
  | naam b => cases b <;> decide
  | bestuurder b => cases b <;> decide

end Wetgeving.WetKwaliteitIncassodienstverlening
