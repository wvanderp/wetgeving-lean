import Wetgeving.Rijk.WetKwaliteitIncassodienstverlening.H03.Handhaving

/-!
# Samenhang: werken zonder registratie is een economisch delict

Art. 1 onder 4° van de Wet op de economische delicten (WED) noemt art. 4 van deze wet. De bestuurlijke boete van art. 16 geldt daar juist niet voor.
-/

namespace Wetgeving.WetKwaliteitIncassodienstverlening

open WetEconomischeDelicten

/-- Het overtreden voorschrift, zoals de WED het opzoekt. -/
def Overtreding.alsVoorschrift : Overtreding → Option Voorschrift
  | .art4 => some { wet := .wetKwaliteitIncassodienstverlening, artikel := nr!"4" }
  | .art11 => some { wet := .wetKwaliteitIncassodienstverlening, artikel := nr!"11" }
  | .art12 => some { wet := .wetKwaliteitIncassodienstverlening, artikel := nr!"12" }
  | .art13 k => some { wet := .wetKwaliteitIncassodienstverlening, artikel := nr!"13", krachtens := k }
  -- Geen voorschrift van deze wet.
  | .awb5_20 => none

/-- **Straf of boete, nooit allebei.** Van de voorschriften van deze wet is alleen art. 4 een economisch delict, en alleen daarvoor kan de minister geen
bestuurlijke boete opleggen. -/
theorem strafOfBoete (o : Overtreding) (v : Voorschrift) (h : o.alsVoorschrift = some v) : (v.categorieen ≠ [] ↔ art16_lid1_boeteMogelijk o = false) := by
  cases o with
  | art13 k => cases k <;> cases h <;> decide +kernel
  | awb5_20 => cases h
  | _ => cases h; decide +kernel

/-- **Zonder registratie incasseren kan een half jaar hechtenis kosten**, of een boete van de vierde categorie, € 27.500. Het blijft een overtreding, ook met opzet. -/
theorem zonderRegistratie_straf (opzet gewoonte : Bool) : (Overtreding.art4.alsVoorschrift.map (·.categorieen)) = some [.art1 .onder4] ∧
    art2_feitsoort (.art1 .onder4) opzet = .overtreding ∧ (Overtreding.art4.alsVoorschrift.bind (art6_maximum · opzet gewoonte false)) = some ⟨.hechtenis, 6, .vierde⟩ ∧
    WetboekVanStrafrecht.art23_lid4_bedrag .vierde = 27500 := by
  cases opzet <;> cases gewoonte <;> decide +kernel

/-- **De strafrechter kan de weg naar het register afsluiten.** Legt hij een stillegging op of een verbod om dit beroep uit te oefenen, dan moet de minister een
bestaande registratie schorsen en een nieuwe weigeren zodra het vonnis vaststaat. Een andere bijkomende straf, zoals openbaarmaking, doet dat niet. -/
theorem bijkomendeStraf_gevolg (s : Art7_BijkomendeStraf) (d : Dag) (hs : s = .stillegging ∨ s = .ontzettingVanRecht .beroep) :
    s.toegestaan false = true ∧ art9_lid1_moet (.voorval (.economischeStraf s)) = true ∧
      art7_weigert false false [⟨.aanvrager, .economischeStraf s, true, d, false⟩] d = true ∧
      art7_weigert false false [⟨.aanvrager, .economischeStraf .openbaarmaking, true, d, false⟩] d = false := by
  rcases hs with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩

end Wetgeving.WetKwaliteitIncassodienstverlening
