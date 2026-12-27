import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.Gemeentewet.H15.Heffing
import Wetgeving.Rijk.Invorderingswet1990.H02.Aanmaning

/-!
# Gemeentewet, hoofdstuk XV: invordering (art. 249–256)

Bron: BWBR0005416, toestand 1 oktober 2026.
<https://wetten.overheid.nl/BWBR0005416/2026-10-01>
-/

namespace Wetgeving.Gemeentewet

/-- Art. 249: artikelen van de Invorderingswet 1990 die niet gelden. De tekst luidt "5, 7c, 20, 2159, 62 en 69"; een art. 2159 bestaat niet.
Interpretatiekeuze: bedoeld is "21, 59". In de officiële XML staan daar twee verwijzingen zonder komma ertussen. -/
@[artikel "249"]
def art249_buitenToepassing : List String := ["5", "7c", "20", "21", "59", "62", "69"]

vereist Invorderingswet1990 art "21" voor art249_buitenToepassing omdat "het eerste deel van \"2159\""
vereist Invorderingswet1990 art "59" voor art249_buitenToepassing omdat "het tweede deel van \"2159\""

/-- Art. 246a bevestigt die lezing: het laat art. 59 en 62 weer van toepassing verklaren, wat alleen zin heeft als art. 249 ze uitzet. -/
@[verkeerdeVerwijzing in "249", staat Invorderingswet1990 "2159", bedoeld Invorderingswet1990 "21" en Invorderingswet1990 "59"]
theorem art249_leesfout : (art246a_terugTeHalen .invorderingswet1990).all art249_buitenToepassing.contains = true := by decide

/-- Art. 249: geldt dit lid van de Invorderingswet 1990? Bij heffing op andere wijze valt ook art. 8 lid 1 weg. -/
@[artikel "249"]
def invorderingswetGeldt (w : Heffingswijze) (art : String) (lid : Nat) : Bool :=
  !art249_buitenToepassing.contains art && !(w == .andere && art == "8" && lid == 1)

/-- Art. 250 lid 1: de laatste betaaldag: die van de verordening, of anders zes weken na de dagtekening (art. 9 Invorderingswet 1990). -/
@[artikel "250" 1]
def art250_betaaldag (dagtekening : Dag) (verordening : Option Dag) : Dag :=
  verordening.getD (Invorderingswet1990.art9_lid1_invorderbaar dagtekening)

vereist Invorderingswet1990 art "9" voor art250_betaaldag omdat "de termijn waarvan de verordening kan afwijken"

/-- Art. 250 lid 2: de belasting kan samen met een andere vordering worden betaald, bijvoorbeeld via de energienota, maar alleen als de
verordening dat bepaalt. -/
@[artikel "250" 2]
def art250_lid2_samenBetalen (inVerordening tegelijkEnOpDezelfdeWijze : Bool) : Bool := inVerordening && tegelijkEnOpDezelfdeWijze

/-- Art. 251: bij een vordering onder derden gelden de regels van de Minister van Financiën, niet die van het college. Dat wijkt af van
art. 231 lid 2 onder a en lid 3. -/
@[artikel "251"]
def art251_regelsVan (vorderingLid1OfLid4 : Bool) : String :=
  if vorderingLid1OfLid4 then "Minister van Financiën" else "college"

vereist Invorderingswet1990 art "19" voor art251_regelsVan omdat "lid 1, 4 en 11: de vordering en de regels daarover"

/-- Art. 252: verrekenen mag ook voordat de betaaltermijn voorbij is. Terug te krijgen en te betalen bedragen vallen tegen elkaar weg;
eerst de rest wordt betaald. Uitkomst: (nog te betalen, nog terug te krijgen). -/
@[artikel "252"]
def art252_verrekend (teInnen uitTeBetalen : Nat) (_termijnVerstreken : Bool) : Nat × Nat := (teInnen - uitTeBetalen, uitTeBetalen - teInnen)

vereist Invorderingswet1990 art "24" voor art252_verrekend omdat "de verrekening zelf"

/-- Verrekenen verandert het saldo niet, en er blijft aan ten hoogste één kant iets over. -/
theorem art252_saldo (a b : Nat) (t : Bool) :
    (art252_verrekend a b t).1 + b = (art252_verrekend a b t).2 + a ∧ ((art252_verrekend a b t).1 = 0 ∨ (art252_verrekend a b t).2 = 0) := by
  simp only [art252_verrekend]; omega

/-! ## Meer belastingplichtigen voor één zaak (art. 253) -/

/-- Art. 253 lid 1 en 2: de aanslag staat op naam van één van hen. Bij genot van een onroerende zaak is zij op de hele zaak verhaalbaar,
zonder op de rechten van de anderen te letten. `aandeel`: zijn deel van de waarde. -/
@[artikel "253" 1, artikel "253" 2]
def art253_verhaalbaar (uitGenotOnroerendeZaak : Bool) (waardeZaak aandeel : Nat) : Nat :=
  if uitGenotOnroerendeZaak then waardeZaak else aandeel

/-- Art. 253 lid 3: het deel van een belastingplichtige naar evenredigheid van zijn belastingplicht (naar beneden afgerond). -/
@[artikel "253" 3]
def art253_deel (aanslag totaal plicht : Nat) : Nat := aanslag * plicht / totaal

/-- Art. 253 lid 3 en 5: wat de betaler op ieder van de anderen kan verhalen, tenzij zij iets anders overeenkwamen. -/
@[artikel "253" 3, artikel "253" 5]
def art253_verhaal (aanslag eigenPlicht : Nat) (anderen : List Nat) (overeenkomst : Option (List Nat)) : List Nat :=
  overeenkomst.getD (anderen.map (art253_deel aanslag (eigenPlicht + anderen.sum)))

/-- De delen van een groep zijn samen nooit meer dan het deel dat bij hun gezamenlijke plicht hoort. -/
theorem art253_delenSamen (aanslag totaal : Nat) (plichten : List Nat) :
    (plichten.map (art253_deel aanslag totaal)).sum ≤ art253_deel aanslag totaal plichten.sum := by
  induction plichten with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, art253_deel] at ih ⊢
    rw [Nat.mul_add]
    refine Nat.le_trans (Nat.add_le_add_left ih _) ?_
    cases Nat.eq_zero_or_pos totaal with
    | inl h => simp [h]
    | inr h =>
      rw [Nat.le_div_iff_mul_le h, Nat.add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

/-- De betaler houdt altijd ten minste zijn eigen deel over: met het verhaal op de anderen kan hij niet verdienen. -/
theorem art253_geenWinst (aanslag eigen : Nat) (anderen : List Nat) (h : 0 < eigen + anderen.sum) :
    (art253_verhaal aanslag eigen anderen none).sum + art253_deel aanslag (eigen + anderen.sum) eigen ≤ aanslag := by
  have h1 := art253_delenSamen aanslag (eigen + anderen.sum) (eigen :: anderen)
  have h2 : art253_deel aanslag (eigen + anderen.sum) (eigen :: anderen).sum = aanslag := by
    simp [art253_deel, List.sum_cons, Nat.mul_div_cancel _ h]
  rw [h2] at h1
  simp only [List.map_cons, List.sum_cons] at h1
  simp only [art253_verhaal, Option.getD_none]
  omega

/-- Drie eigenaren (helft, kwart, kwart) en een aanslag van € 400: de eerste verhaalt tweemaal € 100. -/
example : art253_verhaal 400 2 [1, 1] none = [100, 100] := by decide

/-- Art. 253 lid 4: wie in beroep kan bij de rechtbank: ook een belastingplichtige die niet op het biljet staat. -/
@[artikel "253" 4]
def art253_lid4_beroep (opBiljet belastingplichtige toepassingLid1 : Bool) : Bool := opBiljet || (belastingplichtige && toepassingLid1)

vereist AlgemeneWetInzakeRijksbelastingen art "26a" lid 3 voor art253_lid4_beroep omdat "van overeenkomstige toepassing"

/-! ## Boete en strafrecht, kwijtschelding, deurwaarder (art. 254–256) -/

/-- Art. 254: artikelen van de Algemene wet inzake rijksbelastingen die ook via art. 66 van de Invorderingswet 1990 niet gelden; van
art. 80 alleen lid 2, 3 en 4. -/
@[artikel "254"]
def art254_buitenToepassing : List String := ["76", "82", "84", "86", "87"]

vereist Invorderingswet1990 art "66" voor art254_buitenToepassing omdat "die bepaling verklaart de artikelen van toepassing"

/-- Art. 254 sluit aan op art. 236: wat bij de heffing niet geldt, geldt ook hier niet. -/
theorem art254_volgt236 : art254_buitenToepassing.all art236_buitenToepassing.contains = true := by decide

/-- Wat de raad over kwijtschelding bepaalt (art. 255 lid 2–4). -/
@[artikel "255" 2, artikel "255" 3, artikel "255" 4]
inductive Kwijtscheldingsbeleid where
  /-- Lid 2: niets; de rijksregels gelden. -/
  | rijksregels
  /-- Lid 3: "in het geheel geen". -/
  | geen
  /-- Lid 3: "gedeeltelijk": een percentage van wat de rijksregels geven. -/
  | gedeeltelijk (procent : Nat)
  /-- Lid 4: ruimer, via andere normen voor kosten van bestaan en vermogen; `volgensNormen`: het bedrag dat daaruit volgt. -/
  | ruimer (volgensNormen : Nat) (binnenMinisterieleRegels : Bool)
  deriving DecidableEq, Repr

/-- Art. 255 lid 2–4: de kwijtschelding. `rijk`: het bedrag volgens de rijksregels. Lid 4 kan alleen in het voordeel van de burger werken; een
afwijking buiten de regels van de ministers telt niet. -/
@[artikel "255" 2, artikel "255" 3, artikel "255" 4]
def Kwijtscheldingsbeleid.bedrag (schuld rijk : Nat) : Kwijtscheldingsbeleid → Nat
  | .rijksregels => min schuld rijk
  | .geen => 0
  | .gedeeltelijk p => min schuld rijk * min p 100 / 100
  | .ruimer v ok => min schuld (if ok then max v rijk else rijk)

vereist Invorderingswet1990 art "26" voor Kwijtscheldingsbeleid.bedrag omdat "de kwijtscheldingsregels van de Minister van Financiën"

/-- Alleen langs lid 4 kan een gemeente meer kwijtschelden dan het Rijk; langs lid 3 nooit. -/
theorem Kwijtscheldingsbeleid.lid3NooitRuimer (schuld rijk p : Nat) :
    (Kwijtscheldingsbeleid.gedeeltelijk p).bedrag schuld rijk ≤ Kwijtscheldingsbeleid.rijksregels.bedrag schuld rijk := by
  simp only [bedrag]
  have h : min schuld rijk * min p 100 ≤ min schuld rijk * 100 := Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  exact Nat.div_le_of_le_mul (Nat.le_trans h (Nat.le_of_eq (Nat.mul_comm _ _)))

/-- Lid 4 geeft nooit minder dan de rijksregels. -/
theorem Kwijtscheldingsbeleid.lid4NooitMinder (schuld rijk v : Nat) (ok : Bool) :
    Kwijtscheldingsbeleid.rijksregels.bedrag schuld rijk ≤ (Kwijtscheldingsbeleid.ruimer v ok).bedrag schuld rijk := by
  cases ok <;> simp [bedrag] <;> omega

/-- Art. 255 lid 1: de invorderingsambtenaar verleent de kwijtschelding, niet de raad of het college. -/
@[artikel "255" 1]
def art255_lid1_verlener : Belastingambtenaar := .invordering

/-- Art. 255 lid 5: na oninbaarverklaring door het college hoeft de ambtenaar niet verder in te vorderen. De schuld zelf vervalt daardoor
niet; dat zou kwijtschelding zijn. -/
@[artikel "255" 5]
def art255_lid5_moetInvorderen (oninbaarVerklaardDoor : Option Orgaan) : Bool := oninbaarVerklaardDoor != some .college

/-- Waar een deurwaarder moet optreden (art. 256). -/
@[artikel "256"]
inductive Executieplaats where
  | eigenGemeente | andereGemeente
  /-- Bonaire, Sint Eustatius of Saba. -/
  | bes
  deriving DecidableEq, Repr

/-- Art. 256: naast de deurwaarder van de heffende gemeente is elders ook die van de plaats zelf bevoegd, en desgevraagd verplicht. -/
@[artikel "256"]
def Executieplaats.deurwaarders : Executieplaats → List String
  | .eigenGemeente => ["heffende gemeente"]
  | .andereGemeente => ["heffende gemeente", "gemeente van de plaats"]
  | .bes => ["heffende gemeente", "openbaar lichaam van de plaats"]

/-- De eigen deurwaarder blijft overal bevoegd: art. 256 voegt toe ("naast … mede"), het vervangt niet. -/
theorem Executieplaats.eigenBlijft (e : Executieplaats) : "heffende gemeente" ∈ e.deurwaarders := by cases e <;> simp [deurwaarders]

end Wetgeving.Gemeentewet
