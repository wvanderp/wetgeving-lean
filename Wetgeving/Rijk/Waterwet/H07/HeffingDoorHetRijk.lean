import Wetgeving.Rijk.Invorderingswet1990.H02.Aanmaning
import Wetgeving.Rijk.Waterschapswet.H18.Heffing
import Wetgeving.Rijk.Waterwet.H07.Verontreinigingsheffing

/-!
# Waterwet, art. 7.10–7.13: hoe het Rijk de verontreinigingsheffing heft en int

Bron: BWBR0025458, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0025458/2026-01-01>

Een waterschap volgt hoofdstuk XVIII van zijn eigen wet; deze paragraaf geldt alleen voor lozingen op rijkswater.
-/

namespace Wetgeving.Waterwet

/-- Art. 7.10 lid 1: de wijze van heffen: bij aanslag, over het kalenderjaar. -/
@[artikel "7.10" 1]
def heffingswijze : Gemeentewet.Heffingswijze := .aanslag

/-- Art. 7.10 lid 2: hele artikelen van de "Algemene wet" die niet gelden. Art. 66a en 66b staan er sinds 31 december 2025 bij. -/
@[artikel "7.10" 2]
def art7_10_buitenToepassing : List String := ["37", "38", "39", "47a", "48", "52", "53", "54", "66a", "66b", "76", "82", "84", "86", "87"]

/-- Art. 7.10 lid 2: van deze artikelen gelden alleen enkele leden niet. -/
@[artikel "7.10" 2]
def art7_10_ledenBuitenToepassing : List (String × List Nat) := [("2", [4]), ("80", [2, 3, 4])]

/-- Art. 7.10 lid 2: geldt dit lid van de Algemene wet inzake rijksbelastingen voor de heffing van het Rijk? -/
@[artikel "7.10" 2]
def awrGeldt (artikel : String) (lid : Nat) : Bool := !(art7_10_buitenToepassing.contains artikel || art7_10_ledenBuitenToepassing.any fun (a, leden) => a == artikel && leden.contains lid)

vereist AlgemeneWetInzakeRijksbelastingen art "3a" voor awrGeldt omdat "lid 1: de keuze tussen papieren en digitale berichten"

/-- **Wie op een rivier loost, kan bij het Rijk kiezen voor papieren post; wie op een sloot loost, bij het waterschap niet.** Alles wat hier is uitgezet, is dat ook bij een waterschap; de Waterschapswet zet er elf artikelen extra uit, waaronder art. 3a. -/
theorem awr_naastWaterschapswet : art7_10_buitenToepassing.all (Waterschapswet.art126_buitenToepassing.contains ·) = true ∧ Waterschapswet.art126_buitenToepassing.filter (!art7_10_buitenToepassing.contains ·) = ["3", "3a", "55", "62", "71", "90", "91", "92", "93", "94", "95"] ∧
    art7_10_ledenBuitenToepassing = Waterschapswet.art126_ledenBuitenToepassing ∧ awrGeldt "3a" 1 = true ∧ Waterschapswet.awrGeldt heffingswijze "3a" 1 = false ∧ awrGeldt "80" 1 = true ∧ awrGeldt "80" 2 = false ∧ awrGeldt "52" 1 = false := by decide

/-- Wie bij de heffing van het Rijk in de plaats komt van een functionaris van de belastingdienst (art. 7.10 lid 3 en 4). -/
@[artikel "7.10" 3, artikel "7.10" 4]
inductive Rijksfunctionaris where
  /-- Lid 3: de minister van Infrastructuur en Waterstaat. -/
  | ministerIenW
  /-- Lid 4: een ambtenaar die hij heeft aangewezen. -/
  | aangewezenAmbtenaar
  /-- De Belastingdienst zelf, zoals de ontvanger (art. 7.13 lid 1). -/
  | belastingdienst
  deriving DecidableEq, Repr

/-- Art. 7.10 lid 3 en 4 en 7.13 lid 1: wie de rol vervult. Interpretatiekeuze: `ministerBestuurOfDirecteur` staat hier voor de minister; het bestuur van 's Rijksbelastingen wordt volgens lid 4 een aangewezen ambtenaar. De Tweede Kamer houdt haar eigen rol en geeft `none`. -/
@[artikel "7.10" 3, artikel "7.10" 4, artikel "7.13" 1]
def rijksfunctionaris : Gemeentewet.Rijksorgaan → Option Rijksfunctionaris
  | .ministerBestuurOfDirecteur => some .ministerIenW
  | .functionaris .inspecteur | .ambtenaarBelastingdienst => some .aangewezenAmbtenaar
  | .functionaris .ontvanger | .belastingdeurwaarder => some .belastingdienst
  | .tweedeKamer => none

/-- **Rijkswaterstaat legt de aanslag op, de ontvanger van de Belastingdienst int haar.** Een waterschap doet beide zelf. -/
theorem heffenEnInnen : rijksfunctionaris (.functionaris .inspecteur) = some .aangewezenAmbtenaar ∧ rijksfunctionaris (.functionaris .ontvanger) = some .belastingdienst ∧ Waterschapswet.waterschapsfunctionaris (.functionaris .ontvanger) = .belastingambtenaar .invordering ∧
    rijksfunctionaris .ministerBestuurOfDirecteur = some .ministerIenW ∧ rijksfunctionaris .ambtenaarBelastingdienst = some .aangewezenAmbtenaar ∧ rijksfunctionaris .belastingdeurwaarder = some .belastingdienst ∧ rijksfunctionaris .tweedeKamer = none := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 7.10 lid 5: is het aanwijzingsbesluit bekendgemaakt? In de Staatscourant. -/
@[artikel "7.10" 5]
def aanwijzingBekend (inStaatscourant : Bool) : Bool := inStaatscourant

/-- Art. 7.11 lid 1: op wiens naam de aanslag kan staan als een ruimte of werk bij meer personen in gebruik of beheer is: een van hen, naar keuze van de heffingsambtenaar. -/
@[artikel "7.11" 1]
def magOpNaamVan {P : Type} [DecidableEq P] (gebruikers : List P) (p : P) : Bool := gebruikers.contains p

/-- Art. 7.11 lid 2: kunnen twee aanslagen op één biljet? Alleen van dezelfde soort, voor dezelfde heffingplichtige. -/
@[artikel "7.11" 2]
def art7_11_verenigbaar {P : Type} [DecidableEq P] (a b : Gemeentewet.Aanslag P) : Bool := a.belastingplichtige == b.belastingplichtige && a.soort == b.soort

/-- Van drie bewoners van een woonboot kan elk de aanslag krijgen, de buurman niet. Voor het biljet geldt hetzelfde als bij een waterschap. -/
theorem aanslag_opNaam (a b : Gemeentewet.Aanslag Nat) (s : Bool) : magOpNaamVan [1, 2, 3] 3 = true ∧ magOpNaamVan [1, 2, 3] 4 = false ∧ art7_11_verenigbaar a b = Waterschapswet.art129_verenigbaar a b ∧ aanwijzingBekend s = s := ⟨by decide, by decide, rfl, rfl⟩

/-- Art. 7.12: mag de aangewezen ambtenaar dit? Een plaats betreden, zo nodig met de sterke arm, en monsters nemen, als dat redelijkerwijs nodig is voor de heffing van het Rijk. Een woning alleen met toestemming van de gebruiker. -/
@[artikel "7.12"]
def controleMag (c : Waterschapswet.Controlehandeling) (nodig toestemmingBewoner : Bool) : Bool := nodig && (c != .betreden true || toestemmingBewoner)

/-- **Met toestemming mag de ambtenaar van het Rijk een woonboot binnen; die van het waterschap volgens de letter ook dan niet.** Buiten woningen zijn de bevoegdheden gelijk. -/
theorem controle_naastWaterschapswet (c : Waterschapswet.Controlehandeling) (n t : Bool) : controleMag c n false = c.mag true n ∧ (c ≠ .betreden true → controleMag c n t = c.mag true n) ∧ controleMag (.betreden true) true true = true ∧ (Waterschapswet.Controlehandeling.betreden true).mag true true = false := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · cases n <;> rcases c with (_ | _) | _ <;> rfl
  · intro h; cases n <;> cases t <;> rcases c with (_ | _) | _ <;> simp_all [controleMag, Waterschapswet.Controlehandeling.mag]

/-! ## Art. 7.13: betalen -/

/-- Art. 7.13 lid 1: worden de Invorderingswet 1990 en de Kostenwet toegepast "als was deze heffing een rijksbelasting"? -/
@[artikel "7.13" 1]
def invorderingVolgens : Gemeentewet.Rijksbelastingregeling → Bool
  | .invorderingswet1990 | .kostenwet => true
  | .algemeneWet => false

vereist Invorderingswet1990 art "2" lid 1 voor invorderingVolgens omdat "onder a en i: rijksbelasting en ontvanger"

/-- Art. 7.13 lid 2 en 3: wanneer een voorlopige aanslag moet zijn betaald die in het heffingsjaar zelf is gedagtekend: elke maand een deel, zoveel als er na die maand nog maanden zijn. Zijn dat er twee of minder, dan alles na twee maanden. -/
@[artikel "7.13" 2, artikel "7.13" 3]
def termijnen (dagtekening : Datum) : List Dag :=
  let n := 12 - dagtekening.maand
  if n ≤ 2 then [(dagtekening.plusMaanden 2).nr] else (List.range n).map fun i => (dagtekening.plusMaanden (i + 1)).nr

/-- **Tot en met september betaalt een lozer in dezelfde termijnen als bij de inkomstenbelasting.** -/
theorem termijnen_alsInvorderingswet (d : Datum) (h : d.maand ≤ 9) : termijnen d = Invorderingswet1990.art9_lid5_termijnen d := by
  have h2 : ¬ 12 - d.maand ≤ 2 := by omega
  have h1 : ¬ 12 - d.maand ≤ 1 := by omega
  simp [termijnen, Invorderingswet1990.art9_lid5_termijnen, h2, h1]

/-- **In oktober krijgt een lozer één termijn en een ander belastingplichtige twee; in november en december heeft de lozer langer de tijd**: twee maanden in plaats van zes weken. -/
theorem termijnen_eindeJaar : termijnen ⟨2026, 9, 15⟩ = [Datum.nr ⟨2026, 10, 15⟩, Datum.nr ⟨2026, 11, 15⟩, Datum.nr ⟨2026, 12, 15⟩] ∧ termijnen ⟨2026, 10, 15⟩ = [Datum.nr ⟨2026, 12, 15⟩] ∧ Invorderingswet1990.art9_lid5_termijnen ⟨2026, 10, 15⟩ = [Datum.nr ⟨2026, 11, 15⟩, Datum.nr ⟨2026, 12, 15⟩] ∧
    termijnen ⟨2026, 11, 30⟩ = [Datum.nr ⟨2027, 1, 30⟩] ∧ Invorderingswet1990.art9_lid5_termijnen ⟨2026, 11, 30⟩ = [Datum.nr ⟨2027, 1, 11⟩] ∧ invorderingVolgens .invorderingswet1990 = true ∧ invorderingVolgens .algemeneWet = false ∧ invorderingVolgens .kostenwet = true := by decide +kernel

end Wetgeving.Waterwet
