import Basis.Verwijzing
import Basis.Tijd
import Wetgeving.Rijk.Omgevingswet.H01.Begrippen

/-!
# Omgevingswet, art. 2.4, 2.7, 4.1, 4.2, 4.4 lid 2 en 4.14: het omgevingsplan

Bron: BWBR0037885, toestand van 1 juli 2026. Een plan is hier een lijst regels die elk voor bepaalde
locaties en activiteiten gelden. Daardoor is "strijd met het omgevingsplan" (APV 2:28b, 2:37b,
2:38, 2:38a, 2:39, 3:7, 3:9, 5:18 en 5:23) een berekening over de planregels, en geen invoer.
De inhoud van het plan van Nissewaard staat in `Wetgeving/Gemeente/Nissewaard/OmgevingsplanNissewaard`.
-/

namespace Wetgeving.Omgevingswet

/-- De werking van een planregel over activiteiten (art. 4.1 lid 1, 4.2 lid 1 en 4.4). -/
inductive Regelwerking (Activiteit : Type) where
  /-- De activiteit is verboden. -/
  | verbod (omvat : Activiteit → Bool)
  /-- Art. 4.4 lid 2: verbod om de activiteit zonder omgevingsvergunning te verrichten. -/
  | vergunningplicht (omvat : Activiteit → Bool)
  /-- Art. 4.4 lid 1: verbod om de activiteit zonder voorafgaande melding te verrichten. -/
  | meldplicht (omvat : Activiteit → Bool)
  /-- Art. 4.2 lid 1: de locatie heeft een functie (bestemming); ander gebruik is in strijd
  met die functie. -/
  | functie (toegelaten : Activiteit → Bool)
  /-- Een voorwaarde waaraan de activiteit moet voldoen, zoals een geluidnorm. -/
  | voorwaarde (geldtVoor voldoet : Activiteit → Bool)

/-- Een regel van het omgevingsplan met zijn werkingsgebied. -/
structure Planregel (Locatie Activiteit : Type) where
  /-- Vindplaats, bijvoorbeeld "art. 22.44" of een identificatie van een bestemmingsplan. -/
  bron : String
  geldtOp : Locatie → Bool
  werking : Regelwerking Activiteit

/-- Art. 2.4 en 22.1: één omgevingsplan per gemeente. In de overgangsfase bestaat het uit een
tijdelijk deel (oude besluiten en rijksregels) en een nieuw deel. -/
@[artikel "2.4"]
structure Omgevingsplan (Locatie Activiteit : Type) where
  /-- Art. 22.1 onder a en b: onder meer bestemmingsplannen en beheersverordeningen. -/
  oudeBesluiten : List (Planregel Locatie Activiteit) := []
  /-- Art. 22.1 onder c en 22.2: omgevingsplanregels van rijkswege (de bruidsschat). -/
  rijksregels : List (Planregel Locatie Activiteit) := []
  nieuwDeel : List (Planregel Locatie Activiteit) := []

variable {L A : Type}

/-- Alle regels van het plan samen. -/
def Omgevingsplan.regels (p : Omgevingsplan L A) : List (Planregel L A) :=
  p.oudeBesluiten ++ p.rijksregels ++ p.nieuwDeel

/-- Art. 22.1: het tijdelijke deel. -/
@[artikel "22.1"]
def art22_1_tijdelijkDeel (p : Omgevingsplan L A) : List (Planregel L A) :=
  p.oudeBesluiten ++ p.rijksregels

/-- De regel verbiedt de activiteit op deze locatie. Een vergunning- of meldplicht maakt een
activiteit op zichzelf niet strijdig met het plan (bijlage A, omgevingsplanactiviteit onder a). -/
def Planregel.strijdig (r : Planregel L A) (l : L) (a : A) : Bool :=
  r.geldtOp l && match r.werking with
    | .verbod omvat => omvat a
    | .vergunningplicht _ | .meldplicht _ => false
    | .functie toegelaten => !toegelaten a
    | .voorwaarde geldt voldoet => geldt a && !voldoet a

/-- De regel eist een omgevingsvergunning voor de activiteit op deze locatie. -/
def Planregel.eistVergunning (r : Planregel L A) (l : L) (a : A) : Bool :=
  r.geldtOp l && match r.werking with
    | .vergunningplicht omvat => omvat a
    | _ => false

/-- De regel gaat over de activiteit op deze locatie: hij stelt er een specifieke eis aan.
Een functietoedeling telt niet mee: die geldt voor ieder gebruik en regelt geen onderwerp. -/
def Planregel.regeltSpecifiek (r : Planregel L A) (l : L) (a : A) : Bool :=
  r.geldtOp l && match r.werking with
    | .verbod omvat | .vergunningplicht omvat | .meldplicht omvat => omvat a
    | .voorwaarde geldt _ => geldt a
    | .functie _ => false

/-- Art. 2.4: strijd met het omgevingsplan. Dit is het koppelpunt voor de weigeringsgronden
"strijd met het omgevingsplan" in de APV. -/
@[artikel "2.4"]
def art2_4_strijdMetOmgevingsplan (p : Omgevingsplan L A) (l : L) (a : A) : Bool :=
  p.regels.any (·.strijdig l a)

/-- Art. 4.4 lid 2: het plan eist een omgevingsvergunning. -/
@[artikel "4.4" 2]
def art4_4_lid2_vergunningplicht (p : Omgevingsplan L A) (l : L) (a : A) : Bool :=
  p.regels.any (·.eistVergunning l a)

/-- Art. 4.1 lid 1: het plan stelt voor deze activiteit op deze locatie een specifieke regel. -/
@[artikel "4.1" 1]
def art4_1_planVoorziet (p : Omgevingsplan L A) (l : L) (a : A) : Bool :=
  p.regels.any (·.regeltSpecifiek l a)

/-- De drie vormen van een omgevingsplanactiviteit (bijlage A, onder a–c). -/
inductive Omgevingsplanactiviteit where
  /-- Onder a: vergunningplichtig volgens het plan en er niet mee in strijd. -/
  | binnenplans
  /-- Onder b: vergunningplichtig volgens het plan en ermee in strijd. -/
  | vergunningplichtigEnStrijdig
  /-- Onder c: een andere activiteit die in strijd is met het plan. -/
  | andereStrijdige
  deriving DecidableEq, Repr

/-- Bijlage A, omgevingsplanactiviteit onder a–c: bepaal de vorm uit het plan zelf. -/
@[artikel "1.1"]
def art1_1_omgevingsplanactiviteitVorm (p : Omgevingsplan L A) (l : L) (a : A) :
    Option Omgevingsplanactiviteit :=
  match art4_4_lid2_vergunningplicht p l a, art2_4_strijdMetOmgevingsplan p l a with
  | true, false => some .binnenplans
  | true, true => some .vergunningplichtigEnStrijdig
  | false, true => some .andereStrijdige
  | false, false => none

/-- De berekende vorm bestaat precies als `art1_1_omgevingsplanactiviteit` vervuld is. -/
theorem art1_1_omgevingsplanactiviteitVorm_iff (p : Omgevingsplan L A) (l : L) (a : A) :
    (art1_1_omgevingsplanactiviteitVorm p l a).isSome = true ↔
      art1_1_omgevingsplanactiviteit (art4_4_lid2_vergunningplicht p l a = true)
        (art2_4_strijdMetOmgevingsplan p l a = true) := by
  unfold art1_1_omgevingsplanactiviteitVorm art1_1_omgevingsplanactiviteit
  cases art4_4_lid2_vergunningplicht p l a <;> cases art2_4_strijdMetOmgevingsplan p l a <;> simp

/-- Een regel in het tijdelijke deel geeft evenzeer strijd als een regel in het nieuwe deel: de
APV hoeft voor "strijd met het omgevingsplan" dus geen aparte grond voor oude
bestemmingsplannen te hebben. -/
theorem art22_1_tijdelijkDeel_strijd (p : Omgevingsplan L A) (l : L) (a : A)
    (r : Planregel L A) (hr : r ∈ art22_1_tijdelijkDeel p) (h : r.strijdig l a = true) :
    art2_4_strijdMetOmgevingsplan p l a = true := by
  unfold art2_4_strijdMetOmgevingsplan Omgevingsplan.regels
  rw [List.any_eq_true]
  exact ⟨r, List.mem_append_left _ hr, h⟩

/-! ## Voorbereidingsbesluit (art. 4.14) -/

/-- Art. 4.14: een voorbereidingsbesluit. -/
@[artikel "4.14"]
structure Voorbereidingsbesluit (Locatie Activiteit : Type) where
  /-- Lid 2 en 3 onder a: voorbeschermingsregels, een verbod of een verbod zonder melding of
  vergunning voor activiteiten die nog niet plaatsvinden. -/
  regels : List (Planregel Locatie Activiteit)
  inwerkingtreding : Dag
  /-- Lid 4: de dag een jaar en zes maanden na inwerkingtreding. De kalenderberekening is
  invoer, omdat een maand geen vast aantal dagen heeft. -/
  eindeTermijn : Dag
  /-- Lid 4: dag waarop het binnen de termijn bekendgemaakte plan in werking treedt of is
  vernietigd. -/
  planInWerkingOfVernietigd : Option Dag := none

/-- Art. 4.14 lid 4: gelden de voorbeschermingsregels op deze dag? Als het plan binnen de termijn
is bekendgemaakt (alleen dan is het veld gevuld), eindigen zij bij de inwerkingtreding. -/
@[artikel "4.14" 4]
def art4_14_lid4_geldt (v : Voorbereidingsbesluit L A) (nu : Dag) : Bool :=
  decide (v.inwerkingtreding ≤ nu) && decide (nu < v.planInWerkingOfVernietigd.getD v.eindeTermijn)

/-- Art. 4.14 lid 2: het voorbereidingsbesluit wijzigt het omgevingsplan zelf. -/
@[artikel "4.14" 2]
def art4_14_lid2_metVoorbescherming (p : Omgevingsplan L A) (vs : List (Voorbereidingsbesluit L A))
    (nu : Dag) : Omgevingsplan L A :=
  { p with nieuwDeel := p.nieuwDeel ++ (vs.filter (art4_14_lid4_geldt · nu)).flatMap (·.regels) }

/-- Na afloop van de termijn is het plan weer zoals het was: een verlopen voorbereidingsbesluit laat geen regel achter. -/
theorem art4_14_lid2_naAfloop (p : Omgevingsplan L A) (v : Voorbereidingsbesluit L A) (nu : Dag)
    (h : v.planInWerkingOfVernietigd.getD v.eindeTermijn ≤ nu) : art4_14_lid2_metVoorbescherming p [v] nu = p := by
  have : art4_14_lid4_geldt v nu = false := by simp [art4_14_lid4_geldt, Nat.not_lt.2 h]
  simp [art4_14_lid2_metVoorbescherming, this]

/-! ## Uitsluitend in het omgevingsplan (art. 2.7) -/

/-- Art. 2.7 lid 1 met art. 22.4: regels over de fysieke leefomgeving moeten in het omgevingsplan
staan als de AMvB dat geval aanwijst. Vóór het in art. 22.4 bedoelde tijdstip geldt die plicht
nog niet voor gemeentelijke verordeningen: zij blijven zolang naast het plan bestaan. -/
@[artikel "2.7" 1]
def art2_7_lid1_magInVerordening (aangewezenBijAMvB tijdstipArt22_4Bereikt : Bool) : Bool :=
  !(aangewezenBijAMvB && tijdstipArt22_4Bereikt)

/-- Voor het tijdstip van art. 22.4 mag elke regel nog in een verordening staan; daarna alleen wat de algemene maatregel van bestuur niet aanwijst. -/
theorem art2_7_lid1_overgang (aangewezen : Bool) :
    art2_7_lid1_magInVerordening aangewezen false = true ∧ art2_7_lid1_magInVerordening aangewezen true = !aangewezen := by
  cases aangewezen <;> decide

end Wetgeving.Omgevingswet
