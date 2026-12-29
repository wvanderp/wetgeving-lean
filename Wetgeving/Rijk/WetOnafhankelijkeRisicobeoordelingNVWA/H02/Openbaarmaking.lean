import Basis.Verwijzing
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Wet onafhankelijke risicobeoordeling NVWA, art. 4: vaststellen, doorzenden en openbaar maken

Bron: BWBR0019795, toestand 2021-07-01.
<https://wetten.overheid.nl/BWBR0019795/2021-07-01>
-/

namespace Wetgeving.WetOnafhankelijkeRisicobeoordelingNVWA

/-- Wat de beoordelingseenheid oplevert, naar de drie taken van art. 2 lid 1. -/
@[artikel "2" 1, artikel "4" 1]
inductive Stuk where
  | risicobeoordeling
  | onderzoek
  | advies
  deriving DecidableEq, Repr

/-- Wie bij de autoriteit een rol heeft in art. 4. -/
@[artikel "4" 1, artikel "4" 2]
inductive Functionaris where
  /-- De directeur van de beoordelingseenheid. -/
  | directeur
  | inspecteurGeneraal
  | andereAmbtenaar
  deriving DecidableEq, Repr

/-- Art. 4 lid 1: over welke stukken het artikel gaat: "risicobeoordelingen alsmede [...] de naar aanleiding daarvan opgestelde adviezen". Onderzoek
wordt niet genoemd. -/
@[artikel "4" 1]
def art4_geldtVoor : Stuk → Bool
  | .risicobeoordeling | .advies => true
  | .onderzoek => false

/-- Art. 4 lid 1: het stuk is vastgesteld door wie dat moet doen. -/
@[artikel "4" 1]
def art4_lid1_vastgesteld (door : Functionaris) : Bool := door == .directeur

/-- De doorzending aan de twee ministers (art. 4 lid 2). -/
@[artikel "4" 2]
structure Doorzending where
  vastgesteldDoor : Functionaris
  /-- "onverwijld": een oordeel, de wet noemt geen aantal dagen. -/
  onverwijld : Bool
  integraal : Bool
  aanOnzeMinister : Bool
  aanVWS : Bool
  deriving DecidableEq, Repr

/-- Art. 4 lid 1 en 2: de doorzending is in orde. -/
@[artikel "4" 1, artikel "4" 2]
def Doorzending.inOrde (z : Doorzending) : Bool :=
  art4_lid1_vastgesteld z.vastgesteldDoor && z.onverwijld && z.integraal && z.aanOnzeMinister && z.aanVWS

/-- **De top van de autoriteit kan het oordeel niet zelf vaststellen of inkorten**, en geen van beide ministers mag worden overgeslagen. -/
theorem Doorzending.elkeEis (f : Functionaris) (o i m v : Bool) :
    (Doorzending.mk f o i m v).inOrde = true ↔ f = .directeur ∧ o = true ∧ i = true ∧ m = true ∧ v = true := by
  cases f <;> cases o <;> cases i <;> cases m <;> cases v <;> decide

/-- Art. 4 lid 3: "uiterlijk binnen vier weken na de in het tweede lid bedoelde doorzending". De Algemene termijnenwet schuift een einde in het
weekend of op een feestdag op. -/
@[artikel "4" 3]
def art4_lid3_uiterlijk (doorgezonden : Dag) : Option Dag := AlgemeneTermijnenwet.einddag doorgezonden (.weken 4)

/-- Art. 4 lid 3: is het stuk op tijd openbaar gemaakt? `zoSnelMogelijk`: het kon niet eerder (oordeel). -/
@[artikel "4" 3]
def art4_lid3_opTijd (s : Stuk) (doorgezonden : Dag) (openbaar : Option Dag) (zoSnelMogelijk : Bool) : Bool :=
  !art4_geldtVoor s || (zoSnelMogelijk && openbaar.any fun d =>
    decide (doorgezonden ≤ d) && (art4_lid3_uiterlijk doorgezonden).any fun u => decide (d ≤ u))

set_option maxRecDepth 8000 in
/-- Vier weken na vrijdag 27 november 2026 is het eerste kerstdag; de autoriteit heeft dan tot en met maandag 28 december. Een dag eerder doorgezonden
eindigt de termijn gewoon op donderdag 24 december. -/
theorem art4_lid3_kerst :
    (art4_lid3_uiterlijk (Datum.nr ⟨2026, 11, 27⟩)).map Kalender.datumVan = some ⟨2026, 12, 28⟩ ∧
      (art4_lid3_uiterlijk (Datum.nr ⟨2026, 11, 26⟩)).map Kalender.datumVan = some ⟨2026, 12, 24⟩ := by decide +kernel

/-- **Een onwelkom oordeel kan niet in de la blijven.** Is het doorgezonden, dan is niet openbaar maken altijd een overtreding. -/
theorem art4_lid3_nooitGeheim (s : Stuk) (h : art4_geldtVoor s = true) (d : Dag) (z : Bool) : art4_lid3_opTijd s d none z = false := by
  simp [art4_lid3_opTijd, h]

/-- **De vier weken beginnen pas bij de doorzending.** Hoe lang de inspecteur-generaal ook wacht, lid 3 wordt daar niet door geschonden; alleen
"onverwijld" in lid 2 staat dat in de weg. -/
theorem art4_lid3_wachtenTeltNiet (s : Stuk) (vastgesteld gewacht : Nat) :
    art4_lid3_opTijd s (vastgesteld + gewacht) (some (vastgesteld + gewacht)) true = true := by
  have h : ∃ u, art4_lid3_uiterlijk (vastgesteld + gewacht) = some u := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ := h
  have := AlgemeneTermijnenwet.einddag_nietVroeger (vastgesteld + gewacht) 4 u hu
  have hle : vastgesteld + gewacht ≤ u := by omega
  simp [art4_lid3_opTijd, hu, hle]

/-- **Onderzoek hoeft niet openbaar.** De eenheid doet het onafhankelijk (art. 2), maar art. 4 noemt het niet. -/
theorem art4_onderzoekZonderPlicht (d : Dag) (z : Bool) : art4_lid3_opTijd .onderzoek d none z = true := rfl

/-- Art. 4 lid 4: maakt het stuk deel uit van een breder advies, dan staat het er integraal en "als zodanig herkenbaar" in. -/
@[artikel "4" 4]
def art4_lid4_inOrde (inBrederAdvies integraal herkenbaar : Bool) : Bool := !inBrederAdvies || (integraal && herkenbaar)

/-- De autoriteit mag er iets aan toevoegen, maar de lezer moet zien welk deel van de directeur is. -/
theorem art4_lid4_elkeEis (i h : Bool) : art4_lid4_inOrde true i h = (i && h) ∧ art4_lid4_inOrde false i h = true := ⟨rfl, rfl⟩

end Wetgeving.WetOnafhankelijkeRisicobeoordelingNVWA
