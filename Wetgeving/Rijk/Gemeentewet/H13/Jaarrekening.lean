import Wetgeving.Rijk.Gemeentewet.H13.Begroting

/-!
# Gemeentewet, hoofdstuk XIII: de jaarrekening (art. 197–201)

Bron: BWBR0005416, toestand 31 januari 2024, geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005416/2024-02-09>
-/

namespace Wetgeving.Gemeentewet

/-- De stukken waarmee het college verantwoording aflegt (art. 197 lid 1 en 2 en 213 lid 3 en 4). -/
@[artikel "197" 1, artikel "197" 2, artikel "197" 3]
inductive Verantwoordingsstuk where
  | jaarrekening | jaarverslag
  /-- Verslagen over doelmatigheid en doeltreffendheid (art. 213a lid 2). -/
  | verslag213a
  | accountantsverklaring | verslagVanBevindingen
  deriving DecidableEq, Repr

/-- Art. 197 lid 1–3: wie het stuk levert. Alles ligt ter inzage; de raad beraadslaagt pas twee weken na de kennisgeving
(`beraadslagingToegestaan`). -/
@[artikel "197" 1, artikel "197" 2, artikel "197" 3]
def Verantwoordingsstuk.vanCollege : Verantwoordingsstuk → Bool
  | .accountantsverklaring | .verslagVanBevindingen => false
  | _ => true

/-- De behandeling van de jaarrekening (art. 198). -/
@[artikel "198"]
structure Jaarrekeningbehandeling where
  boekjaar : Nat
  /-- Lid 2: de raad vindt dat onrechtmatige baten, lasten of balansmutaties aan vaststelling in de weg staan; de dag waarop het college
  dat standpunt ontving. -/
  bezwaar : Option Dag := none
  /-- Lid 3: de dag van het voorstel voor een indemniteitsbesluit, met een reactie op de bedenkingen. -/
  indemniteitsvoorstel : Option Dag := none
  /-- Lid 4: de dag waarop de raad over dat voorstel besloot. -/
  besluitOverVoorstel : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 198 lid 3: de laatste dag voor het voorstel: twee maanden na ontvangst van het standpunt. -/
@[artikel "198" 2, artikel "198" 3]
def Jaarrekeningbehandeling.voorstelUiterlijk (j : Jaarrekeningbehandeling) : Option Dag :=
  j.bezwaar.bind (AlgemeneTermijnenwet.einddag · (.maanden 2))

/-- Art. 198 lid 1 en 4: mag de raad de jaarrekening op deze dag vaststellen? In het jaar na het boekjaar, en als er een voorstel voor
een indemniteitsbesluit ligt pas na het besluit daarover. Wat dat besluit inhoudt, maakt niet uit. -/
@[artikel "198" 1, artikel "198" 4]
def Jaarrekeningbehandeling.magVaststellen (j : Jaarrekeningbehandeling) (dag : Datum) : Bool :=
  dag.jaar == j.boekjaar + 1 && (j.indemniteitsvoorstel.isNone || j.besluitOverVoorstel.any (· ≤ dag.nr))

/-- Een voorstel waarover de raad niet beslist, houdt de vaststelling tegen. -/
theorem Jaarrekeningbehandeling.eerstVoorstel (j : Jaarrekeningbehandeling) (v : Dag) (d : Datum) (h : j.indemniteitsvoorstel = some v)
    (hb : j.besluitOverVoorstel = none) : j.magVaststellen d = false := by simp [magVaststellen, h, hb]

/-- Art. 199: vaststelling ontlast de collegeleden voor het beheer dat in de jaarrekening is verantwoord, behalve bij onregelmatigheden
die later in rechte blijken. -/
@[artikel "199"]
def art199_ontlast (vastgesteld inJaarrekeningVerantwoord laterInRechteGeblekenOnregelmatig : Bool) : Bool :=
  vastgesteld && inJaarrekeningVerantwoord && !laterInRechteGeblekenOnregelmatig

/-- Art. 200: de laatste dag van inzending aan gedeputeerde staten: twee weken na de vaststelling, en in elk geval 14 juli. -/
@[artikel "200"]
def art200_uiterlijk (boekjaar : Nat) (vaststelling : Dag) : Dag := min (vaststelling + weken 2) (Datum.nr ⟨boekjaar + 1, 7, 14⟩)

/-- Art. 200: op tijd ingezonden. -/
@[artikel "200"]
def art200_tijdig (boekjaar : Nat) (vaststelling inzending : Dag) : Bool :=
  decide (vaststelling ≤ inzending) && decide (inzending ≤ art200_uiterlijk boekjaar vaststelling)

/-- Ook hier wringen de termijnen: de raad mag tot 31 december vaststellen, maar na 14 juli is inzenden altijd te laat. Dat kan twee jaar
later leiden tot goedkeuring van de begroting (art. 203 lid 2 onder b). -/
example : ({ boekjaar := 2023 } : Jaarrekeningbehandeling).magVaststellen ⟨2024, 9, 26⟩ = true ∧
    art200_tijdig 2023 (Datum.nr ⟨2024, 9, 26⟩) (Datum.nr ⟨2024, 9, 26⟩) = false ∧
    art200_tijdig 2023 (Datum.nr ⟨2024, 6, 27⟩) (Datum.nr ⟨2024, 7, 11⟩) = true := by decide +kernel

/-- Art. 203 lid 2 onder b: van welk begrotingsjaar af een te late jaarrekening gevolgen heeft: "het tweede aan het begrotingsjaar
voorafgaande jaar". -/
@[artikel "203" 2]
def art203_lid2_b_begrotingsjaar (boekjaar : Nat) : Nat := boekjaar + 2

/-- Art. 201: wie de jaarrekening vaststelt als de raad dat niet of niet naar behoren doet: gedeputeerde staten. Hetzelfde geldt voor
het indemniteitsbesluit. -/
@[artikel "201"]
def art201_doorGedeputeerdeStaten (raadStelderVast naarBehoren : Bool) : Bool := !(raadStelderVast && naarBehoren)

end Wetgeving.Gemeentewet
