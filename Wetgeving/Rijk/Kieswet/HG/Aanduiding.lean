import Wetgeving.Rijk.Kieswet.HC.Termijnen

/-!
# Kieswet, hoofdstuk G: registratie van de aanduiding en het logo van een politieke groepering

Bron: BWBR0004627, toestand 1 oktober 2026 (zie `HA/Begrippen.lean`). Met de verwante regels van art. Q 6, Y 10, Y 11, Ya 15,
Ya 25 en Ya 26.

Of een aanduiding in strijd is met de openbare orde, "geheel of in hoofdzaak overeenstemt" met een andere of anderszins
misleidt, is een oordeel; de uitkomst is invoer. De lengte rekent Lean zelf uit.
-/

namespace Wetgeving.Kieswet

/-- De rechtsvorm van de groepering. -/
inductive Rechtsvorm where
  | verenigingVolledigRechtsbevoegd
  | stichting
  | anders
  deriving DecidableEq, Repr

/-- Art. G 1–G 3 lid 1 en Q 6 lid 2: een vereniging met volledige rechtsbevoegdheid; bij het waterschap ook een stichting
(art. G 2a lid 1). -/
@[artikel "G 1" 1, artikel "G 2" 1, artikel "G 2a" 1, artikel "G 3" 1, artikel "Q 6" 2]
def art_G1_rechtsvorm (orgaan : Vertegenwoordiging) : Rechtsvorm → Bool
  | .verenigingVolledigRechtsbevoegd => true
  | .stichting => orgaan == .algemeenBestuur
  | .anders => false

/-- De waarborgsom voor registratie in eurocent (of dollarcent): art. G 1–G 3 lid 2, Q 6 lid 3, Ya 15 lid 1 en Ya 25 lid 2.
Voor het Europees Parlement en de Eerste Kamer geldt het bedrag van art. G 1. -/
@[artikel "G 1" 2, artikel "G 2" 2, artikel "G 2a" 2, artikel "G 3" 2, artikel "Q 6" 3, artikel "Ya 15" 1,
  artikel "Ya 25" 2]
def art_G1_lid2_waarborgsom : Vertegenwoordiging → Nat
  | .tweedeKamer | .europeesParlement | .eersteKamer => 45000
  | .provincialeStaten | .algemeenBestuur | .kiescollegeNietIngezetenen | .kiescollegeCaribisch => 22500
  | .gemeenteraad | .eilandsraad => 11250

/-- Art. G 1–G 3 lid 4 onder d: ten hoogste 35 letters of andere tekens (ook art. H 3 lid 3 en R 7 lid 2). -/
@[artikel "G 1" 4, artikel "H 3" 3, artikel "R 7" 2]
def art_G1_lid4d_teLang (aanduiding : String) : Bool := decide (35 < aanduiding.length)

/-- Wat voor de afwijzingsgronden moet vaststaan. -/
structure Registratieverzoek where
  aanduiding : String
  strijdigOpenbareOrde : Bool := false
  /-- Overeenstemming, met gevaar voor verwarring, met een eerdere aanduiding die voor dit register telt. Dat zijn ook de
  aanduidingen in de hogere registers (art. G 2, G 2a en G 3 lid 4 onder b, Q 6 lid 4, Y 10 en Ya 25 lid 4). -/
  verwarringMetEerdere : Bool := false
  anderszinsMisleidend : Bool := false
  /-- Overeenstemming met een verboden en ontbonden rechtspersoon. -/
  overeenstemmingVerbodenRechtspersoon : Bool := false
  deriving DecidableEq, Repr

/-- Art. G 1–G 3 lid 4 onder a tot en met e. -/
@[artikel "G 1" 4, artikel "G 2" 4, artikel "G 2a" 4, artikel "G 3" 4]
inductive Afwijzingsgrond where
  | a_openbareOrde | b_verwarring | c_misleidend | d_teLang | e_verbodenRechtspersoon
  /-- Onder f: op dezelfde dag een gelijkluidend verzoek dat zelf niet moet worden afgewezen. -/
  | f_zelfdeDag
  deriving DecidableEq, Repr

/-- Zijn de gronden a tot en met e van toepassing? -/
@[artikel "G 1" 4]
def art_G1_lid4_gronden (r : Registratieverzoek) : List Afwijzingsgrond :=
  (if r.strijdigOpenbareOrde then [.a_openbareOrde] else []) ++
  (if r.verwarringMetEerdere then [.b_verwarring] else []) ++
  (if r.anderszinsMisleidend then [.c_misleidend] else []) ++
  (if art_G1_lid4d_teLang r.aanduiding then [.d_teLang] else []) ++
  (if r.overeenstemmingVerbodenRechtspersoon then [.e_verbodenRechtspersoon] else [])

/-- Art. G 1–G 3 lid 4: alle gronden. `zelfdeDag` zijn gelijkluidende verzoeken van dezelfde dag. -/
@[artikel "G 1" 4, artikel "G 2" 4, artikel "G 2a" 4, artikel "G 3" 4, artikel "Q 6" 4, artikel "Y 10", artikel "Ya 25" 4]
def art_G1_lid4_afwijzing (r : Registratieverzoek) (zelfdeDag : List Registratieverzoek) : List Afwijzingsgrond :=
  art_G1_lid4_gronden r ++
    if zelfdeDag.any fun s => (art_G1_lid4_gronden s).isEmpty then [.f_zelfdeDag] else []

/-- Twee gelijkluidende verzoeken op één dag zonder andere gebreken worden allebei afgewezen. -/
theorem art_G1_lid4f_beideAfgewezen (r s : Registratieverzoek) (hr : art_G1_lid4_gronden r = [])
    (hs : art_G1_lid4_gronden s = []) :
    art_G1_lid4_afwijzing r [s] = [.f_zelfdeDag] ∧ art_G1_lid4_afwijzing s [r] = [.f_zelfdeDag] := by
  simp [art_G1_lid4_afwijzing, hr, hs]

/-- Art. G 1a lid 2 onder a: een logo kan er alleen bij als de aanduiding is geregistreerd. De andere gronden zijn die van
de aanduiding, zonder de lengte. -/
@[artikel "G 1a" 2, artikel "Y 11a"]
def art_G1a_lid2_logoToegestaan (aanduidingGeregistreerd openbareOrde verwarring misleidend verbodenRechtspersoon
    zelfdeDag : Bool) : Bool :=
  aanduidingGeregistreerd && !(openbareOrde || verwarring || misleidend || verbodenRechtspersoon || zelfdeDag)

/-- Art. G 1–G 3 lid 7: wanneer de aanduiding uit het register gaat. -/
@[artikel "G 1" 7, artikel "G 2" 7, artikel "G 2a" 7, artikel "G 3" 7]
def art_G1_lid7_schrappen (opgehouden opVerzoek verbodenEnOntbonden : Bool)
    (geldigeLijstBijLaatsteVerkiezing : Bool) : Bool :=
  opgehouden || opVerzoek || verbodenEnOntbonden || !geldigeLijstBijLaatsteVerkiezing

/-! ## Art. G 4, Q 6 lid 1 en Ya 26: doorwerking -/

/-- Art. G 4 lid 1, Q 6 lid 1, Y 11 en Ya 26 lid 1: geldt een registratie voor `van` ook voor `naar`?
* Tweede Kamer: ook provinciale staten, waterschap, gemeenteraad en de verkiezingen die daarvan de regels volgen, en de Eerste
  Kamer;
* provinciale staten: ook de gemeenteraad, maar niet het waterschap ("onderscheidenlijk");
* eilandsraad: ook het kiescollege van het openbaar lichaam;
* Europees Parlement: nergens anders, want art. G 1 lid 8 blijft buiten toepassing. -/
@[artikel "G 4" 1, artikel "Q 6" 1, artikel "Y 11", artikel "Ya 26" 1]
def art_G4_lid1_werktDoor (van naar : Vertegenwoordiging) : Bool :=
  van == naar || match van, naar with
    | .tweedeKamer, .europeesParlement => false
    | .tweedeKamer, _ => true
    | .provincialeStaten, .gemeenteraad => true
    | .eilandsraad, .kiescollegeCaribisch => true
    | _, _ => false

/-- Art. G 4 lid 2 en Ya 26 lid 2: het lagere bureau sluit de doorwerking uit bij verwarring met een aanduiding die daar al
van een ander is geregistreerd. -/
@[artikel "G 4" 2, artikel "Ya 26" 2]
def art_G4_geldt (van naar : Vertegenwoordiging) (verwarringMetEigenRegister : Bool) : Bool :=
  van == naar || (art_G4_lid1_werktDoor van naar && (naar == .eersteKamer || !verwarringMetEigenRegister))

/-- Art. G 4 lid 3 en Ya 26 lid 3: die beslissing valt uiterlijk op de veertiende dag na de dagtekening van het blad. -/
@[artikel "G 4" 3, artikel "Ya 26" 3]
def art_G4_lid3_uiterlijk (dagtekening : Dag) : Dag := art_Z12_verschuif (dagtekening + 14)

-- "ONS Nissewaard" past; een aanduiding van 36 tekens niet.
example : art_G1_lid4d_teLang "ONS Nissewaard" = false ∧
    art_G1_lid4d_teLang "Partij voor de Duidelijke Aanduiding" = true := by decide

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- Vijfendertig tekens past nog, met spaties en al; het zesendertigste niet. -/
theorem art_G1_vijfendertig : art_G1_lid4d_teLang "Partij voor Duidelijke Aanduidingen" = false ∧ art_G1_lid4d_teLang "Partij voor Duidelijke Aanduidingen!" = true := by decide

/-- **Eén verkiezing overslaan kost een partij haar naam.** De aanduiding blijft alleen staan als de partij nog bestaat, er niet om vraagt, niet verboden is en de laatste keer meedeed. -/
theorem art_G1_lid7_blijft (o v b l : Bool) : art_G1_lid7_schrappen o v b l = false ↔ o = false ∧ v = false ∧ b = false ∧ l = true := by
  cases o <;> cases v <;> cases b <;> cases l <;> decide

/-- Een logo komt er alleen bij een geregistreerde naam, en elk van de vijf andere gronden houdt het tegen. -/
theorem art_G1a_elkeEis (r a b c d e : Bool) : art_G1a_lid2_logoToegestaan r a b c d e = true ↔ r = true ∧ a = false ∧ b = false ∧ c = false ∧ d = false ∧ e = false := by
  cases r <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- **Alleen bij het waterschap kan een stichting meedoen.** Een vereniging met volledige rechtsbevoegdheid kan dat overal. -/
theorem art_G1_stichting (o : Vertegenwoordiging) : (art_G1_rechtsvorm o .stichting = true ↔ o = .algemeenBestuur) ∧ art_G1_rechtsvorm o .verenigingVolledigRechtsbevoegd = true ∧
    art_G1_rechtsvorm o .anders = false := by cases o <;> decide

/-- **Een naam werkt naar beneden door, niet opzij.** Van de staten naar de raad wel, naar het waterschap niet, en van de Tweede Kamer niet naar het Europees Parlement. Verwarring met
een eigen registratie houdt de doorwerking tegen, behalve bij de Eerste Kamer: daar is geen eigen register. -/
theorem art_G4_doorwerking (w : Bool) : art_G4_geldt .provincialeStaten .gemeenteraad w = !w ∧ art_G4_geldt .provincialeStaten .algemeenBestuur w = false ∧
    art_G4_geldt .tweedeKamer .europeesParlement w = false ∧ art_G4_geldt .tweedeKamer .eersteKamer w = true ∧ art_G4_geldt .eilandsraad .kiescollegeCaribisch w = !w := by cases w <;> decide

/-- Het lagere bureau heeft twee weken: na een blad van dinsdag 8 september tot en met dinsdag 22 september 2026. -/
theorem art_G4_tweeWeken : art_G4_lid3_uiterlijk (Datum.nr ⟨2026, 9, 8⟩) = Datum.nr ⟨2026, 9, 22⟩ := by decide

end Wetgeving.Kieswet
