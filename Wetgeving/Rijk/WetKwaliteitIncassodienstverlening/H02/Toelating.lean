import Wetgeving.Rijk.WetEconomischeDelicten.H02.Straffen
import Wetgeving.Rijk.WetKwaliteitIncassodienstverlening.H02.Registratie

/-!
# Wet kwaliteit incassodienstverlening, hoofdstuk 2: buiten behandeling laten, weigeren, schorsen en doorhalen (art. 6, 7, 9, 10 en 17)

Bron: BWBR0046685, toestand 1 oktober 2026. <https://wetten.overheid.nl/BWBR0046685/2026-10-01>

De wet kijkt niet alleen naar de aanvrager, maar ook naar zijn bestuurders en naar andere incassobureaus waarbij zij zijn betrokken. Zolang een
uitspraak niet vaststaat, blijft de aanvraag liggen (art. 6); staat zij vast, dan volgt een weigering (art. 7).

Art. 17 staat hier, omdat een doorhaling voor straf dezelfde gevolgen heeft als die van art. 10 lid 1 onder c.
-/

namespace Wetgeving.WetKwaliteitIncassodienstverlening

/-! ## Doorhalen (art. 10 en 17) -/

/-- Waarom een registratie wordt doorgehaald. -/
@[artikel "10" 1, artikel "17"]
inductive Doorhalingsgrond where
  /-- Art. 10 lid 1 onder a: op eigen verzoek. -/
  | verzoek
  /-- Art. 10 lid 1 onder b. -/
  | overlijden
  /-- Art. 10 lid 1 onder c: met de juiste gegevens was anders beslist. -/
  | onjuisteGegevens
  /-- Art. 17 onder a: in ernstige mate niet voldaan aan art. 11, 12 of 13. -/
  | ernstigeOvertreding
  /-- Art. 17 onder b: in ernstige mate niet gehandeld als een goede verrichter. -/
  | ernstigOnbehoorlijk
  deriving DecidableEq, Repr

/-- De gronden die meetellen voor art. 6 lid 1 onder c, 7 lid 1 onder f en 9 lid 3 onder b en c. -/
@[artikel "10" 1, artikel "17"]
def Doorhalingsgrond.verwijtbaar : Doorhalingsgrond → Bool
  | .onjuisteGegevens | .ernstigeOvertreding | .ernstigOnbehoorlijk => true
  | .verzoek | .overlijden => false

/-! ## Wat iemand kan zijn overkomen -/

/-- De maatregelen van art. 6 lid 1 onder a, 7 lid 1 onder b en 9 lid 1 onder d. -/
@[artikel "6" 1, artikel "7" 1, artikel "9" 1]
inductive Persoonsmaatregel where
  | curatele | faillissement | schuldsanering | surseance
  /-- Gijzeling wegens schulden. -/
  | gijzeling
  deriving DecidableEq, Repr

vereist Faillissementswet voor Persoonsmaatregel omdat "faillissement, surseance van betaling en schuldsanering"

/-- Om wie het gaat. -/
inductive Rol where
  | aanvrager
  | bestuurder
  /-- Een (andere) verrichter of aanbieder waarbij de aanvrager of zijn bestuurder is betrokken. -/
  | verbondenBureau
  deriving DecidableEq, Repr

/-- Wat er is gebeurd. -/
inductive Voorval where
  /-- `loopt`: de maatregel duurt nog. -/
  | maatregel (m : Persoonsmaatregel) (loopt : Bool)
  | registratieGeschorst
  | registratieDoorgehaald (g : Doorhalingsgrond)
  /-- Een bijkomende straf voor een economisch delict (art. 7 WED). -/
  | economischeStraf (s : WetEconomischeDelicten.Art7_BijkomendeStraf)
  /-- Ontzetting volgens art. 28 lid 1 Wetboek van Strafrecht. -/
  | ontzet (r : WetboekVanStrafrecht.Recht)
  deriving DecidableEq, Repr

/-- Art. 7 lid 1 onder d en e, en 9 lid 1 onder b en c: de onderneming is stilgelegd (art. 7 onder c WED), of iemand mag het beroep niet uitoefenen
(art. 28 lid 1 onder 5° Sr, ook via art. 7 onder a WED). -/
@[artikel "7" 1, artikel "9" 1]
def Voorval.beroepsverbod : Voorval → Bool
  | .economischeStraf .stillegging | .economischeStraf (.ontzettingVanRecht .beroep) | .ontzet .beroep => true
  | _ => false

/-- Een feit uit het verleden of heden dat de minister bij een aanvraag bekijkt. -/
structure Antecedent where
  rol : Rol
  voorval : Voorval
  /-- De uitspraak of het besluit staat vast. -/
  onherroepelijk : Bool
  op : Dag
  /-- Naar het oordeel van de minister is aannemelijk gemaakt dat de aanvrager of bestuurder geen verwijt treft. -/
  geenVerwijt : Bool := false
  deriving DecidableEq, Repr

/-- "binnen de laatste vijf jaar, terug te rekenen vanaf de datum van de aanvraag". Precies vijf jaar geleden telt niet meer mee. -/
@[artikel "7" 1]
def Antecedent.binnenVijfJaar (a : Antecedent) (aanvraag : Dag) : Bool := decide (a.op ≤ aanvraag) && decide (aanvraag < Kalender.jarenLater a.op 5)

/-! ## Buiten behandeling laten (art. 6) -/

/-- Art. 6 lid 1 onder a–c. -/
@[artikel "6" 1]
def Antecedent.houdtOp (a : Antecedent) : Bool :=
  match a.voorval with
  | .maatregel _ loopt => loopt && !a.onherroepelijk
  | .registratieGeschorst => a.rol != .bestuurder
  | .registratieDoorgehaald g => a.rol != .bestuurder && g.verwijtbaar && !a.onherroepelijk
  | .economischeStraf _ | .ontzet _ => false

/-- **Art. 6 lid 1**: de aanvraag blijft liggen. Onder d: ook als de kosten van de aanvraag (art. 20 lid 1 onder b) niet zijn voldaan. -/
@[artikel "6" 1]
def art6_lid1_buitenBehandeling (as : List Antecedent) (kostenVoldaan : Bool) : Bool := as.any Antecedent.houdtOp || !kostenVoldaan

/-- Art. 6 lid 2: de termijn van art. 5 lid 3 staat stil tot de omstandigheid voorbij is én de aanvrager vraagt om verder te gaan. Uitkomst: de laatste
dag voor de beslissing, zonder verschuiving naar een werkdag, of `none` zolang de termijn stilstaat. -/
@[artikel "6" 2]
def art6_lid2_uiterlijk (ontvangen begin : Dag) (voorbij verzocht : Option Dag) : Option Dag :=
  match voorbij, verzocht with
  | some v, some z => some (ontvangen + 91 + (max v z - begin))
  | _, _ => none

/-- **De aanvrager moet zelf aan de bel trekken.** Is het beletsel weg maar vraagt hij niets, dan blijft de termijn stilstaan. Wacht hij tien dagen met
zijn verzoek, dan komt de beslissing tien dagen later. -/
theorem art6_lid2_zelfVragen (o b v : Nat) (h : b ≤ v) : art6_lid2_uiterlijk o b (some v) none = none ∧
    art6_lid2_uiterlijk o b (some v) (some (v + 10)) = (art6_lid2_uiterlijk o b (some v) (some v)).map (· + 10) := by
  refine ⟨rfl, ?_⟩
  have h1 : max v (v + 10) = v + 10 := Nat.max_eq_right (Nat.le_add_right v 10)
  have h2 : o + 91 + (v + 10 - b) = o + 91 + (v - b) + 10 := by omega
  show some (o + 91 + (max v (v + 10) - b)) = some (o + 91 + (max v v - b) + 10)
  rw [h1, Nat.max_self, h2]

/-! ## Weigeren (art. 7) -/

/-- Art. 7 lid 1 onder b–f. -/
@[artikel "7" 1]
def Antecedent.weigert (a : Antecedent) (aanvraag : Dag) : Bool :=
  a.onherroepelijk &&
    match a.voorval with
    | .maatregel m loopt =>
        (loopt && a.rol != .verbondenBureau) ||
          ((m == .faillissement || m == .surseance) && a.binnenVijfJaar aanvraag && !a.geenVerwijt)
    | .registratieGeschorst => false
    | .registratieDoorgehaald g => a.rol != .bestuurder && g.verwijtbaar && a.binnenVijfJaar aanvraag && !a.geenVerwijt
    | v@(.economischeStraf _) | v@(.ontzet _) => a.rol != .verbondenBureau && v.beroepsverbod

/-- **Art. 7**: de minister moet weigeren. `vreesVoorOvertreding` is zijn verwachting volgens lid 1 onder a. Die grond vervalt voor wie al in een andere
staat is toegelaten met gelijkwaardige bescherming (lid 2); de andere gronden niet. -/
@[artikel "7" 1, artikel "7" 2]
def art7_weigert (vreesVoorOvertreding gelijkwaardigToegelaten : Bool) (as : List Antecedent) (aanvraag : Dag) : Bool :=
  (vreesVoorOvertreding && !gelijkwaardigToegelaten) || as.any (·.weigert aanvraag)

/-- Art. 5 lid 2: die buitenlandse registratie vervangt ook de uiteenzetting over art. 11–13 bij de aanvraag. -/
@[artikel "5" 1, artikel "5" 2]
def art5_uiteenzettingInOrde (uiteenzetting gelijkwaardigToegelaten : Bool) : Bool := uiteenzetting || gelijkwaardigToegelaten

/-- **Een buitenlandse vergunning helpt niet na een faillissement.** Zij neemt de uiteenzetting en de toets op het gedrag weg, meer niet. -/
theorem art7_lid2_buitenland (v : Bool) (as : List Antecedent) (d : Dag) : art5_uiteenzettingInOrde false true = true ∧
    art7_weigert v true as d = as.any (·.weigert d) := by simp [art5_uiteenzettingInOrde, art7_weigert]

/-- **Art. 6 en 7 sluiten op elkaar aan** voor de aanvrager en zijn bestuurders: een lopende maatregel houdt de aanvraag op zolang de uitspraak niet
vaststaat, en leidt daarna tot weigering. Een van beide geldt altijd, en nooit allebei. -/
theorem art6_art7_aansluiting (a : Antecedent) (m : Persoonsmaatregel) (d : Dag) (hv : a.voorval = .maatregel m true) (hr : a.rol ≠ .verbondenBureau) :
    a.weigert d = !a.houdtOp := by
  cases ho : a.onherroepelijk <;> simp [Antecedent.weigert, Antecedent.houdtOp, hv, ho, hr]

/-- **Bevinding: bij een verbonden bureau helpt het verliezen van het hoger beroep.** Is zo'n bureau onder curatele gesteld, in de schuldsanering of
gegijzeld en staat dat nog niet vast, dan blijft de aanvraag liggen (art. 6 lid 1 onder a). Staat het wel vast, dan is er geen beletsel meer: art. 7 lid 1
onder b noemt alleen de aanvrager en de bestuurder, en onder c alleen faillissement en surseance. -/
theorem art7_verbondenBureau (a : Antecedent) (m : Persoonsmaatregel) (d : Dag) (hv : a.voorval = .maatregel m true) (hr : a.rol = .verbondenBureau)
    (hm : m ≠ .faillissement ∧ m ≠ .surseance) : a.houdtOp = !a.onherroepelijk ∧ a.weigert d = false := by
  simp [Antecedent.weigert, Antecedent.houdtOp, hv, hr, hm]

/-- **Een oud faillissement telt vijf jaar mee**, tenzij de aanvrager geen verwijt treft. Een schuldsanering die voorbij is, telt meteen niet meer. -/
theorem art7_lid1_c_vijfJaar : let f (m : Persoonsmaatregel) (geenVerwijt : Bool) : Antecedent :=
      ⟨.aanvrager, .maatregel m false, true, Datum.nr ⟨2024, 6, 1⟩, geenVerwijt⟩
    (f .faillissement false).weigert (Datum.nr ⟨2029, 5, 31⟩) = true ∧ (f .faillissement false).weigert (Datum.nr ⟨2029, 6, 1⟩) = false ∧
    (f .faillissement true).weigert (Datum.nr ⟨2026, 1, 1⟩) = false ∧ (f .schuldsanering false).weigert (Datum.nr ⟨2026, 1, 1⟩) = false := by
  decide +kernel

/-- **Bevinding: wie zelf stopt, ontloopt de vijf jaar.** De minister moet een registratie doorhalen als het bureau erom vraagt (art. 10 lid 1 onder a), ook
als hij al van plan was haar voor straf door te halen. Een doorhaling op verzoek telt bij een nieuwe aanvraag niet mee onder f; dan blijft alleen de
verwachting van onder a over. -/
theorem art7_lid1_f_eigenVerzoek (a : Antecedent) (d : Dag) (hv : a.voorval = .registratieDoorgehaald .verzoek) :
    a.weigert d = false ∧ a.houdtOp = false := by simp [Antecedent.weigert, Antecedent.houdtOp, hv, Doorhalingsgrond.verwijtbaar]

/-! ## Schorsen (art. 9) -/

/-- Waarom een registratie wordt geschorst. -/
@[artikel "9" 1, artikel "9" 3]
inductive Schorsingsgrond where
  /-- Lid 1 onder a, 1°: vrijheidsontneming na een veroordeling wegens een misdrijf. -/
  | veroordeling
  /-- Lid 1 onder a, 2°. -/
  | voorlopigeHechtenis
  /-- Lid 1 onder b, c en d. -/
  | voorval (v : Voorval)
  /-- Lid 3 onder a: niet voldaan aan een vordering van een toezichthouder (art. 5:20 lid 1 Awb). -/
  | nietMeegewerkt
  /-- Lid 3 onder b en c: een voornemen tot doorhaling. -/
  | voornemenDoorhaling (g : Doorhalingsgrond)
  deriving DecidableEq, Repr

/-- Art. 9 lid 1: de minister moet schorsen. De uitspraak hoeft niet vast te staan. -/
@[artikel "9" 1]
def art9_lid1_moet : Schorsingsgrond → Bool
  | .veroordeling | .voorlopigeHechtenis => true
  | .voorval (.maatregel _ loopt) => loopt
  | .voorval v => v.beroepsverbod
  | .nietMeegewerkt | .voornemenDoorhaling _ => false

/-- Art. 9 lid 3: de minister kan schorsen. -/
@[artikel "9" 3]
def art9_lid3_kan : Schorsingsgrond → Bool
  | .nietMeegewerkt => true
  | .voornemenDoorhaling g => g.verwijtbaar
  | _ => false

/-- **Wat bij een nieuwe aanvraag tot weigering leidt, leidt bij een bestaande registratie tot schorsing.** Dat geldt voor de lopende maatregelen, de
stillegging en het beroepsverbod van het bureau en zijn bestuurders. Alleen het verleden (art. 7 lid 1 onder c en f) telt daar niet. -/
theorem art9_volgtArt7 (a : Antecedent) (d : Dag) (hr : a.rol ≠ .verbondenBureau) (h : a.weigert d = true)
    (hn : ∀ m, a.voorval ≠ .maatregel m false) (hg : ∀ g, a.voorval ≠ .registratieDoorgehaald g) : art9_lid1_moet (.voorval a.voorval) = true := by
  cases hv : a.voorval with
  | maatregel m l => cases l with
    | true => rfl
    | false => exact absurd hv (hn m)
  | registratieGeschorst => simp [Antecedent.weigert, hv] at h
  | registratieDoorgehaald g => exact absurd hv (hg g)
  | economischeStraf s => simp [Antecedent.weigert, hv, hr] at h; simpa [art9_lid1_moet] using h.2
  | ontzet r => simp [Antecedent.weigert, hv, hr] at h; simpa [art9_lid1_moet] using h.2

/-- **Niet meewerken kost een bureau misschien zijn registratie, maar dat is een keuze van de minister.** Voorlopige hechtenis van een bestuurder laat hem geen
keuze. -/
theorem art9_moetOfKan (g : Schorsingsgrond) : (art9_lid1_moet g && art9_lid3_kan g) = false ∧ art9_lid1_moet .voorlopigeHechtenis = true ∧
    art9_lid3_kan .nietMeegewerkt = true := by
  refine ⟨?_, rfl, rfl⟩
  cases g <;> simp [art9_lid1_moet, art9_lid3_kan]

end Wetgeving.WetKwaliteitIncassodienstverlening
