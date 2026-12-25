import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.Bezwaar

/-!
# Wet open overheid, hoofdstuk 6 en 7: meerjarenplan en adviescollege

Bron: BWBR0045754, toestand 2026-08-15.
<https://wetten.overheid.nl/BWBR0045754/2026-08-15>
-/

namespace Wetgeving.WetOpenOverheid

/-- Art. 7.1 lid 2: een voorzitter en ten hoogste vier andere leden. -/
@[artikel "7.1" 1, artikel "7.1" 2]
def art7_1_samenstelling (voorzitters andereLeden : Nat) : Bool := voorzitters == 1 && decide (andereLeden ≤ 4)

/-- Het college telt dus nooit meer dan vijf mensen. -/
theorem art7_1_hoogstensVijf (v a : Nat) (h : art7_1_samenstelling v a = true) : v + a ≤ 5 := by
  simp only [art7_1_samenstelling, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h; omega

/-- Wie bij het adviescollege over een bestuursorgaan klaagt (art. 7.2 lid 4). -/
@[artikel "7.2" 4]
inductive Klager where
  | journalist | wetenschapper
  /-- Een andere groep "met een beroepsmatig belang", als het college haar in aanmerking laat komen. -/
  | andereBeroepsgroep (erkend : Bool)
  | burger
  deriving DecidableEq, Repr

/-- Art. 7.2 lid 4 en 7.3 lid 1: het college bemiddelt en adviseert over de klacht. -/
@[artikel "7.2" 4, artikel "7.3" 1]
def Klager.kanTerecht : Klager → Bool
  | .journalist | .wetenschapper => true
  | .andereBeroepsgroep erkend => erkend
  | .burger => false

/-! ## De bezwaartermijn tijdens de klacht (art. 7.3) -/

/-- Een klacht over een besluit waartegen bezwaar openstaat (art. 7.3 lid 2). -/
@[artikel "7.3" 2]
structure Klacht where
  klager : Klager := .journalist
  /-- De laatste dag van de bezwaartermijn zonder klacht (art. 6:7 en 6:8 Awb). -/
  eindeBezwaartermijn : Dag
  verzonden : Dag
  /-- De dag van het advies, of van het bericht dat er geen advies komt. -/
  bericht : Dag
  deriving DecidableEq, Repr

/-- Art. 7.3 lid 2 met 7.2 lid 4: het aantal dagen opschorting. Alleen de klacht van iemand die bij het college terechtkan, telt. De opschorting begint op de dag na verzending; de dag van het bericht telt weer mee, net als de dag van herstel
in art. 7:10 lid 2 Awb. -/
@[artikel "7.3" 2]
def Klacht.dagenOpgeschort (k : Klacht) : Nat :=
  if k.klager.kanTerecht && decide (k.verzonden < k.eindeBezwaartermijn) then ({ verzocht := k.verzonden, geeindigd := k.bericht } : Awb.Herstelverzoek).dagen else 0

/-- Art. 7.3 lid 2: de laatste dag voor bezwaar, vóór een correctie voor weekend of feestdag. -/
@[artikel "7.3" 2]
def Klacht.nieuwEinde (k : Klacht) : Dag := k.eindeBezwaartermijn + k.dagenOpgeschort

/-- **Wie eerst naar het adviescollege gaat, verspeelt zijn bezwaartermijn niet**, mits hij de klacht op tijd verstuurt. Na het bericht heeft hij nog de
dagen die hij overhad. -/
theorem Klacht.restBlijft (k : Klacht) (hk : k.klager.kanTerecht = true) (h1 : k.verzonden < k.eindeBezwaartermijn)
    (h2 : k.verzonden < k.bericht) : k.nieuwEinde + 1 = k.bericht + (k.eindeBezwaartermijn - k.verzonden) := by
  have k' : ∀ e v b : Nat, v < e → v < b → e + (b - v - 1) + 1 = b + (e - v) := by omega
  simp only [nieuwEinde, dagenOpgeschort, hk, h1, decide_true, Bool.and_self, ite_true, Awb.Herstelverzoek.dagen]
  exact k' _ _ _ h1 h2

/-- **Een gewone burger die bij het adviescollege klaagt, verspeelt wel zijn bezwaartermijn.** Het college is er voor journalisten, wetenschappers en
andere erkende beroepsgroepen; zijn klacht schort niets op. -/
theorem Klacht.burger (k : Klacht) (h : k.klager = .burger ∨ k.klager = .andereBeroepsgroep false) : k.nieuwEinde = k.eindeBezwaartermijn := by
  rcases h with h | h <;> simp [nieuwEinde, dagenOpgeschort, h, Klager.kanTerecht]

/-- Een klacht na afloop van de bezwaartermijn heropent die niet. -/
theorem Klacht.teLaat (k : Klacht) (h : k.eindeBezwaartermijn ≤ k.verzonden) : k.nieuwEinde = k.eindeBezwaartermijn := by
  simp [nieuwEinde, dagenOpgeschort, Nat.not_lt.2 h]

/-- Art. 7.3 lid 3: de laatste dag voor de beslissing op bezwaar: twee weken na het bericht, "in afwijking van artikel 7:10, eerste lid". -/
@[artikel "7.3" 3]
def Klacht.beslissenUiterlijk (k : Klacht) : Dag := k.bericht + weken 2

/-- **Bevinding: de beslistermijn kan al voorbij zijn voordat de bezwaartermijn afloopt.** Zij begint bij het bericht van het college, niet bij het
bezwaar. Had de klager nog meer dan vijftien dagen over, dan kan hij op tijd bezwaar maken terwijl het bestuursorgaan al te laat is. -/
theorem Klacht.beslistermijnVoorbij (k : Klacht) (hk : k.klager.kanTerecht = true) (h1 : k.verzonden + 15 < k.eindeBezwaartermijn)
    (h2 : k.verzonden < k.bericht) :
    k.beslissenUiterlijk < k.nieuwEinde := by
  have h3 : k.verzonden < k.eindeBezwaartermijn := Nat.lt_of_le_of_lt (Nat.le_add_right _ 15) h1
  have k' : ∀ e v b : Nat, v + 15 < e → v < b → b + 7 * 2 < e + (b - v - 1) := by omega
  simp only [beslissenUiterlijk, weken, nieuwEinde, dagenOpgeschort, hk, h3, decide_true, Bool.and_self, ite_true, Awb.Herstelverzoek.dagen]
  exact k' _ _ _ h1 h2

/-- Volgens art. 7:10 lid 1 Awb kan dat nooit: die termijn begint pas na de bezwaartermijn. -/
theorem art7_10_nooitVoorbij (einde d : Dag) (c v : Bool) (h : Awb.art7_10_uitersteBeslisdag einde c v = some d) : einde < d := by
  have k : ∀ e d n : Nat, e + 7 * n ≤ d → 0 < n → e < d := by omega
  exact k _ _ _ (AlgemeneTermijnenwet.einddag_nietVroeger _ _ _ h) (by cases c <;> cases v <;> decide)

/-! ## Gegevens bij het college (art. 7.4 en 7.5) -/

/-- Art. 7.4 en 7.5: wat er gebeurt met een verzoek op grond van deze wet dat aan het college is gericht. -/
@[artikel "7.5" 2]
inductive CollegeVerzoek where
  | zelfBeslissen | doorzendenAanBestuursorgaan
  deriving DecidableEq, Repr

/-- Art. 7.5 lid 2: gaat het om informatie die een bestuursorgaan aan het college gaf, dan beslist dat bestuursorgaan. -/
@[artikel "7.4", artikel "7.5" 2]
def art7_5_lid2 (vanBestuursorgaanGekregen : Bool) : CollegeVerzoek :=
  if vanBestuursorgaanGekregen then .doorzendenAanBestuursorgaan else .zelfBeslissen

/-- Art. 7.5 lid 1: leden en medewerkers zwijgen over documenten die het bestuursorgaan niet openbaar maakte. -/
@[artikel "7.5" 1]
def art7_5_lid1_zwijgen (krachtensWetGekregen openbaarGemaakt : Bool) : Bool := krachtensWetGekregen && !openbaarGemaakt

/-- **Via het adviescollege komt niemand aan geheime stukken:** het college zwijgt erover en stuurt een verzoek terug. -/
theorem art7_5_geenOmweg : art7_5_lid1_zwijgen true false = true ∧ art7_5_lid2 true = .doorzendenAanBestuursorgaan := by decide

/-! ## Digitale informatiehuishouding (hoofdstuk 6 en art. 10.2f) -/

/-- Art. 6.1 en 10.2f lid 1: de plicht om digitale documenten duurzaam toegankelijk te maken geldt tot hoofdstuk 6 bij koninklijk besluit vervalt. -/
@[artikel "6.1", artikel "10.2f" 1]
def art6_1_geldt (vervallenOp : Option Dag) (dag : Dag) : Bool := !vervallenOp.any (· ≤ dag)

/-- Art. 10.2f lid 1: de voordracht voor dat besluit komt niet eerder dan vier weken nadat het ontwerp aan beide Kamers is overgelegd. -/
@[artikel "10.2f" 1]
def art10_2f_voordrachtMag (overgelegd voordracht : Dag) : Bool := decide (overgelegd + weken 4 ≤ voordracht)

/-- **De Kamers hebben altijd vier weken om in te grijpen voordat de plicht verdwijnt.** -/
theorem art10_2f_vierWeken (overgelegd voordracht vervalt d : Dag) (h : art10_2f_voordrachtMag overgelegd voordracht = true)
    (hv : voordracht ≤ vervalt) (hd : d < overgelegd + weken 4) : art6_1_geldt (some vervalt) d = true := by
  have h' : overgelegd + weken 4 ≤ voordracht := of_decide_eq_true h
  have : ¬ vervalt ≤ d := Nat.not_le.2 (Nat.lt_of_lt_of_le hd (Nat.le_trans h' hv))
  simp [art6_1_geldt, this]

/-- Zolang er geen koninklijk besluit is, blijft de plicht bestaan. -/
theorem art6_1_zonderBesluit (d : Dag) : art6_1_geldt none d = true := rfl

end Wetgeving.WetOpenOverheid
