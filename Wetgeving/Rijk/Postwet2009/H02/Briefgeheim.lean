import Wetgeving.Rijk.Grondwet.H01.Persoon

/-!
# Postwet 2009, art. 4 en 5: het briefgeheim bij de post

Bron: BWBR0025572, toestand 1 januari 2019. <https://wetten.overheid.nl/BWBR0025572/2019-01-01>
-/

namespace Wetgeving.Postwet2009

open Grondwet (Communicatie_Inbreuk art13_lid2_toegestaan)

/-- Art. 4: schendt deze inbreuk "het grondwettelijk briefgeheim"? Dat bepaalt art. 13 van de Grondwet. -/
@[artikel "4"]
def art4_geschonden (i : Communicatie_Inbreuk) : Bool := !art13_lid2_toegestaan i

/-- Een gesloten poststuk dat het postbedrijf wil openen (art. 5). -/
@[artikel "5"]
structure Opening where
  onbestelbaar : Bool
  /-- Het stuk kan "niet aan de afzender (…) worden teruggegeven". -/
  terugNaarAfzenderKan : Bool
  /-- "op last van de kantonrechter van de rechtbank Den Haag" -/
  lastKantonrechter : Bool
  /-- "uitsluitend ter opsporing van de voor teruggave of aflevering nodige gegevens" -/
  alleenVoorAdres : Bool
  deriving DecidableEq, Repr

/-- Art. 5: mag het postbedrijf dit gesloten poststuk openen? -/
@[artikel "5"]
def art5_magOpenen (o : Opening) : Bool :=
  o.onbestelbaar && !o.terugNaarAfzenderKan && o.lastKantonrechter && o.alleenVoorAdres

/-- De opening als inbreuk op het briefgeheim: art. 5 bepaalt het geval, de kantonrechter machtigt. -/
@[artikel "5"]
def Opening.inbreuk (o : Opening) : Communicatie_Inbreuk :=
  { gevalBepaaldBij := if art5_magOpenen o then .wet else .geen, machtigingRechter := o.lastKantonrechter }

/-- **Art. 5 past precies binnen het briefgeheim van de Grondwet.** Openen volgens art. 5 schendt art. 4 niet; elke andere opening door het
postbedrijf wel. -/
theorem art5_grondwet13 (o : Opening) : art4_geschonden o.inbreuk = !art5_magOpenen o := by
  obtain ⟨a, b, c, d⟩ := o
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Wetgeving.Postwet2009
