"""Arithmetic graph used to evaluate the lineup equations."""

from .validated_three_body import Interval, _rational


class _Expression:
    def __init__(self, graph, index):
        self.graph, self.index = graph, index

    def __add__(self, other):
        other = self.graph.coerce(other)
        return self.graph.node("add", self.index, other.index)

    __radd__ = __add__

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + (-self.graph.coerce(other))

    def __rsub__(self, other):
        return self.graph.coerce(other) + (-self)

    def __mul__(self, other):
        if not isinstance(other, _Expression):
            coefficient = other if isinstance(other, Interval) else Interval.point(other, self.graph.bits)
            return self.graph.node("scale", self.index, coefficient)
        return self.graph.node("mul", self.index, other.index)

    __rmul__ = __mul__

    def __truediv__(self, scalar):
        # Preserve an exact rational scalar; conversion to an interval is still
        # outward and therefore harmless, but exact scalar division is tighter.
        return self.graph.node("rational_scale", self.index, 1/_rational(scalar))


class _Graph:
    def __init__(self, bits):
        self.bits, self.nodes, self.lookup = bits, [], {}

    def node(self, operation, *arguments):
        key = (operation,)+arguments
        if key not in self.lookup:
            self.lookup[key] = len(self.nodes)
            self.nodes.append(key)
        return _Expression(self, self.lookup[key])

    def coerce(self, value):
        if isinstance(value, _Expression):
            if value.graph is not self:
                raise ValueError("Mixed coefficient graphs.")
            return value
        interval = value if isinstance(value, Interval) else Interval.point(value, self.bits)
        return self.node("constant", interval)
